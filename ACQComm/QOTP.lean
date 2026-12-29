/-
# Quantum One-Time Pad (`qotp`, `qotp_secure`, `qotp_secure_holds`)

Proves exact (`0`-error, unconditional, standard Lean axioms only) Constructive Cryptography
security and availability of the single-qubit **Quantum One-Time Pad (QOTP)** in `ACQuantum.QSys`:

```
  [ key : KEY (Bool × Bool), qch : QCHAN_EAV ]  -[ qotp, 0 ]->  qsec : QCHAN_SEC
```

- **Alice (`qotp.enc`)**: on `Send q`, reads `k : Bool × Bool` from `KEY`, applies `pauli k`
  (`X^{k.1} Z^{k.2}`) to `q`, and sends the encrypted qubit on `QCHAN_EAV`.
- **Bob (`qotp.dec`)**: on `Receive`, receives `(ok, q)` from `QCHAN_EAV`; if `ok`, reads `k`
  from `KEY` and applies `unpauli k` (`Z^{k.2} X^{k.1}`) to recover `q`.
- **Simulator (`qotp_secure.sim`)**: simulates `E.Take` with the maximally mixed state
  `maxMixed1 = unif Bool` (without ever seeing Alice's qubit!) and forwards `E.Pass` to
  `qsec.Deliver`.

## Proof structure

1. **Exact security (`qotp_secure_dist`, error `0`)**:
   `fuse_hsys` fuses both mixed classical/hybrid worlds into unit-free flat `HSystem`s (`Q = Qb`),
   linked through one intermediate system `realDropK` (which erases the dead key `k ↦ none` once
   `taken = true`):
     `idealFused ──(twirl + pauli_unpauli)──► realDropK ◄──(drop dead k)── realFused`
2. **Exact availability (`qotp_available`, error `0`)**:
   `qotp_secure_dist.available` + `fuse_hsys` reduces availability to a 3-port classical-flag
   invariant between `sim ; forwardQEav` and `deliverQSec`.
-/
import ACQComm.Resources

open AcSpec ACLang ACStd ACQuantum ACQuantum.Qubit ACQuantum.QSys ACQuantum.Route
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

noncomputable section

namespace ACQComm.QOTP

/-- The maximally mixed single-qubit state `I/2 : 𝟙_ QSys ⟶ Qb`. -/
def maxMixed1 : 𝟙_ QSys ⟶ Qb := ACLang.Uniform.unif (C := QSys) (X := Bool)

model ACQuantum.QSys

set_option acspec.hybrid true

protocol qotp where
  assumes key : KEY (Bool × Bool)
  assumes qch : QCHAN_EAV
  builds  qsec : QCHAN_SEC

  converter enc at A :=
    on out.Send q =>
      k <- key.Read
      q' <- pauli k q
      qch.Send q'
      reply out.Sent

  converter dec at B :=
    on out.Receive =>
      (ok, q) <- qch.Receive
      when not ok: reply out.Got (false, q)
      k <- key.Read
      q' <- unpauli k q
      reply out.Got (true, q')

claim qotp_secure :
  [ key : KEY (Bool × Bool), qch : QCHAN_EAV ] -[ qotp, 0 ]-> qsec : QCHAN_SEC
where
  simulator sim :=
    state taken  : Bool := false
    state passed : Bool := false
    on out.qch.Take =>
      sent <- qsec.Read
      when not sent or taken or passed:
        w <- vac1
        reply out.qch.Taken (false, w)
      taken := true
      w <- maxMixed1
      reply out.qch.Taken (true, w)
    on out.qch.Pass =>
      sent <- qsec.Read
      when not sent or taken or passed:
        reply out.qch.Done
      passed := true
      qsec.Deliver
      reply out.qch.Done

/-! ## Intermediate system `realDropK` (erasing dead `k` once `taken = true`) -/

private abbrev OutIface : QIface QSys :=
  QCHAN_SEC.H.sum ((QIface.ofCIface (KEY.E (C := QSys) (Bool × Bool))).sum QCHAN_EAV.E)

private abbrev idE :
    AC.Relabel ((KEY.E (C := QSys) (Bool × Bool)).iface ⊕ᵢ QCHAN_EAV.E.iface)
      ((KEY.E (C := QSys) (Bool × Bool)).iface ⊕ᵢ QCHAN_EAV.E.iface) where
  f := id
  hIn _ := rfl
  hOut _ := rfl

private abbrev DropKState := Option (Bool × Bool) × QCHAN_EAV.State

private abbrev realDropK : HSystem (QIface.empty (C := QSys)) OutIface where
  S := DropKState
  canS := inferInstance
  Q := Qb
  init := HProg.draw (Bool × Bool) inferInstance inferInstance inferInstance
    (fun k => .map vac1 (.pure (some k, { sent := false, taken := false, passed := false, received := false })))
  handle
    | .inl (.inl .Send), _, (ok, c) =>
      if !c.sent then
        .map (((ok.elim (𝟙 Qb) pauli) ⊗ₘ AC.Affine.discard Qb) ≫ (ρ_ Qb).hom ≫ (λ_ Qb).inv)
          (.pure ((), (ok, { c with sent := true })))
      else
        .map ((AC.Affine.discard Qb ▷ Qb) ≫ (λ_ Qb).hom ≫ (λ_ Qb).inv)
          (.pure ((), (ok, c)))
    | .inl (.inr .Receive), _, (ok, c) =>
      if c.passed && !c.received then
        .map ((λ_ Qb).hom ≫ (ok.elim (𝟙 Qb) unpauli) ≫ (ρ_ Qb).inv ≫ (Qb ◁ vac1))
          (.pure (true, (ok, { c with received := true })))
      else
        .map ((λ_ Qb).hom ≫ (λ_ Qb).inv ≫ (vac1 ▷ Qb))
          (.pure (false, (ok, c)))
    | .inr (.inl e), _, _ => nomatch e
    | .inr (.inr .Take), _, (ok, c) =>
      if c.sent && !c.taken && !c.passed then
        .map ((λ_ Qb).hom ≫ (ρ_ Qb).inv ≫ (Qb ◁ vac1))
          (.pure (true, (none, { c with taken := true })))
      else
        .map ((λ_ Qb).hom ≫ (λ_ Qb).inv ≫ (vac1 ▷ Qb))
          (.pure (false, (ok, c)))
    | .inr (.inr .Pass), _, (ok, c) =>
      if c.sent && !c.taken && !c.passed then
        .pure ((), (ok, { c with passed := true }))
      else
        .pure ((), (ok, c))

/-! ## Simulation invariants and quantum helpers -/

private theorem mm_unpauli_pauli (k : Bool × Bool) (M : Matrix Qb Qb ℂ) :
    mm (unpauli k) (mm (pauli k) M) = M := by
  have h := congrArg QSys.mm (pauli_unpauli k)
  simpa [QSys.mm_comp, QSys.mm_id] using congrFun (congrArg DFunLike.coe h) M

private theorem mm_sample_pauli (M : Matrix Qb Qb ℂ) :
    mm (ACLang.sample (C := QSys) (Bool × Bool) pauli) M =
      mm (AC.Affine.discard Qb ≫ maxMixed1) M :=
  congrFun (congrArg DFunLike.coe (congrArg QSys.mm ACQuantum.Qubit.twirl)) M

private abbrev qotpIdealInv (s : qotp_secure.sim.State × QCHAN_SEC.State) : Prop :=
  (!s.2.sent → !s.1.taken ∧ !s.1.passed ∧ !s.2.delivered ∧ !s.2.received) ∧
  !(s.1.taken && s.1.passed) ∧
  (s.2.delivered = s.1.passed) ∧
  (s.2.received → s.1.passed)

private def mapIdealToDropK (s : qotp_secure.sim.State × QCHAN_SEC.State) :
    Qb ⟶ AC.reg QSys DropKState ⊗ Qb :=
  let c : QCHAN_EAV.State :=
    { sent := s.2.sent, taken := s.1.taken, passed := s.1.passed, received := s.2.received }
  if s.1.taken then
    (AC.Affine.discard Qb ≫ vac1) ≫ writeP (C := QSys) (none, c) Qb
  else
    ACLang.sample (C := QSys) (Bool × Bool) fun k =>
      (if s.2.sent && !s.2.received then pauli k else 𝟙 Qb) ≫
        writeP (C := QSys) (some k, c) Qb

private abbrev qotpRealInv (s : (Bool × Bool) × QCHAN_EAV.State) : Prop :=
  !(s.2.taken && s.2.passed) ∧ (s.2.taken → s.2.sent)

private def mapRealToDropK (s : (Bool × Bool) × QCHAN_EAV.State) :
    Qb ⟶ AC.reg QSys DropKState ⊗ Qb :=
  writeP (C := QSys) (if s.2.taken then none else some s.1, s.2) Qb

/-! ## Security (`qotp_secure_dist`), Availability (`qotp_available`), and Headline Theorem -/

set_option maxHeartbeats 600000 in
/-- **Exact `0`-error Constructive Cryptography security of QOTP** against all quantum distinguishers. -/
theorem qotp_secure_dist :
    AC.Secure Set.univ ((KEY (C := QSys) (Bool × Bool)).pair QCHAN_EAV) qotp QCHAN_SEC
      (qotp_secure.sim.comp (AC.Converter.relay idE)) (fun _ => 0) := by
  intro D _
  suffices hq :
      (QCHAN_SEC.comp (AC.Converter.parR QCHAN_SEC.H.iface
        (qotp_secure.sim.comp (AC.Converter.relay idE)))).q =
      (((KEY (C := QSys) (Bool × Bool)).pair QCHAN_EAV).comp
        (qotp.parL ((KEY.E (C := QSys) (Bool × Bool)).iface ⊕ᵢ QCHAN_EAV.E.iface))).q by
    rw [AC.dist_q hq rfl, AC.dist_self]
  apply Eq.trans; · fuse_hsys [QCHAN_SEC, qotp_secure]
  symm; apply Eq.trans; · fuse_hsys [KEY, QCHAN_EAV, qotp]
  symm
  refine congrArg (· ≫ _) ?_
  refine Eq.trans (ACLang.homOn_toConv_q (R₂ := realDropK.res) ?_)
    (ACLang.homOn_toConv_q (R₂ := realDropK.res) ?_).symm
  · -- Arrow 1: `idealFused ⟶ realDropK`
    refine HSystem.hom_of_inv_both _ realDropK qotpIdealInv
      ({ taken := false, passed := false }, { sent := false, delivered := false, received := false })
      (by decide) mapIdealToDropK ?_ ?_ ?_
    · hprog_simp [qotpIdealInv]; decide
    · hprog_simp [realDropK, mapIdealToDropK]
      refine sample_congr fun k => ?_
      qroute [vac1]
    · intro j q s hs
      rcases s with ⟨⟨taken, passed⟩, ⟨sent, delivered, received⟩⟩
      rcases j with (a | b) | (e | e')
      · -- `A.Send`
        cases a; cases q
        rcases hs with ⟨hns, htp, hdp, hrp⟩
        cases sent
        · rcases hns rfl with ⟨ht, hp, hd, hr⟩
          cases taken; swap; · cases ht
          cases passed; swap; · cases hp
          cases delivered; swap; · cases hd
          cases received; swap; · cases hr
          refine ⟨by hprog_simp [qotpIdealInv]; decide, ?_⟩
          hprog_simp [realDropK, mapIdealToDropK, Option.elim]
          refine sample_congr fun k => ?_
          hprog_simp [realDropK, mapIdealToDropK, Option.elim]
          qroute [vac1]
        · cases taken <;> cases received <;>
            (refine ⟨by hprog_simp; exact ⟨hns, htp, hdp, hrp⟩, ?_⟩
             hprog_simp [realDropK, mapIdealToDropK, Option.elim]
             try (refine sample_congr fun k => ?_; try hprog_simp [realDropK, mapIdealToDropK, Option.elim])
             qroute [vac1])
      · -- `B.Receive`
        cases b; cases q
        cases sent <;> cases taken <;> cases passed <;> cases delivered <;> cases received
        all_goals
          try (exfalso; revert hs; unfold qotpIdealInv; decide)
        all_goals
          refine ⟨by hprog_simp [qotpIdealInv]; decide, ?_⟩
          hprog_simp [realDropK, mapIdealToDropK, Option.elim]
          try (refine sample_congr fun k => ?_; try hprog_simp [realDropK, mapIdealToDropK, Option.elim])
          qroute [vac1, mm_unpauli_pauli]
      · exact nomatch e
      · cases e'
        · -- `E.qch.Take`
          cases q
          cases sent <;> cases taken <;> cases passed <;> cases delivered <;> cases received
          all_goals
            try (exfalso; revert hs; unfold qotpIdealInv; decide)
          all_goals
            refine ⟨by hprog_simp [qotpIdealInv]; decide, ?_⟩
            hprog_simp [mapIdealToDropK, Option.elim]
            first
              | (refine sample_congr fun k => ?_; hprog_simp [realDropK, mapIdealToDropK]; qroute [vac1])
              | (qroute [vac1]; done)
              | (conv_rhs => enter [2, k]; rw [realDropK.step_written (.inr (.inr .Take))]
                 hprog_simp [realDropK, mapIdealToDropK, qObj]
                 rw [← ACLang.sample_comp_hom, ← sample_whiskerLeft, ACQuantum.Qubit.twirl]
                 qroute [vac1, maxMixed1])
        · -- `E.qch.Pass`
          cases q
          cases sent <;> cases taken <;> cases passed <;> cases delivered <;> cases received
          all_goals
            try (exfalso; revert hs; unfold qotpIdealInv; decide)
          all_goals
            refine ⟨by hprog_simp [qotpIdealInv]; decide, ?_⟩
            hprog_simp [realDropK, mapIdealToDropK, Option.elim]
            try refine sample_congr fun k => ?_
            hprog_simp [realDropK, mapIdealToDropK, Option.elim]
            qroute [vac1]
  · -- Arrow 2: `realFused ⟶ realDropK`
    refine HSystem.hom_of_inv_both _ realDropK qotpRealInv
      ((false, false), { sent := false, taken := false, passed := false, received := false })
      (by decide) mapRealToDropK ?_ ?_ ?_
    · hprog_simp [KEY.init.eq_def, qotpRealInv]; exact fun _ => by decide
    · hprog_simp [KEY.init.eq_def, realDropK, mapRealToDropK]
      refine sample_congr fun k => ?_
      qroute [vac1, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    · intro j q s hs
      rcases s with ⟨k, ⟨sent, taken, passed, received⟩⟩
      rcases j with (a | b) | (e | e')
      · cases a; cases q
        rcases hs with ⟨htp, hts⟩
        cases sent <;> cases taken
        · refine ⟨by hprog_simp [KEY.handler.eq_def, qotpRealInv]; simp_all, ?_⟩
          hprog_simp [KEY.handler.eq_def, realDropK, mapRealToDropK, Option.elim]
          qroute [vac1, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        · exact Bool.noConfusion (hts rfl)
        · refine ⟨by hprog_simp [KEY.handler.eq_def, qotpRealInv]; simp_all, ?_⟩
          hprog_simp [KEY.handler.eq_def, realDropK, mapRealToDropK, Option.elim]
          qroute [vac1, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        · refine ⟨by hprog_simp [KEY.handler.eq_def, qotpRealInv]; simp_all, ?_⟩
          hprog_simp [KEY.handler.eq_def, realDropK, mapRealToDropK, Option.elim]
          qroute [vac1, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      · cases b; cases q
        rcases hs with ⟨htp, hts⟩
        cases taken <;> cases passed <;> cases received
        all_goals
          try (exfalso; exact Bool.noConfusion htp)
        all_goals
          refine ⟨by hprog_simp [KEY.handler.eq_def, qotpRealInv]; simp_all, ?_⟩
          hprog_simp [KEY.handler.eq_def, realDropK, mapRealToDropK, Option.elim]
          qroute [vac1, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      · exact nomatch e
      · cases e'
        · cases q
          cases sent <;> cases taken <;> cases passed
          all_goals
            try (exfalso; rcases hs with ⟨htp, hts⟩; simp_all; done)
          all_goals
            refine ⟨by hprog_simp [KEY.handler.eq_def, qotpRealInv]; try decide, ?_⟩
            hprog_simp [KEY.handler.eq_def, realDropK, mapRealToDropK, Option.elim]
            qroute [vac1, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        · cases q
          cases sent <;> cases taken <;> cases passed
          all_goals
            try (exfalso; rcases hs with ⟨htp, hts⟩; simp_all; done)
          all_goals
            refine ⟨by hprog_simp [KEY.handler.eq_def, qotpRealInv]; try decide, ?_⟩
            hprog_simp [KEY.handler.eq_def, realDropK, mapRealToDropK, Option.elim]
            qroute [vac1, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]

set_option maxHeartbeats 400000 in
/-- **Exact `0`-error availability of QOTP**. -/
theorem qotp_available :
    AC.Available Set.univ ((KEY (C := QSys) (Bool × Bool)).pair QCHAN_EAV) qotp QCHAN_SEC
      (((KEY.skip (C := QSys) (Bool × Bool)).par forwardQEav).comp qotp_secure.zeta)
      deliverQSec (fun _ => 0) := by
  have h := qotp_secure_dist.available (𝒟a := Set.univ)
    (βR := ((KEY.skip (C := QSys) (Bool × Bool)).par forwardQEav).comp qotp_secure.zeta)
    (βF := deliverQSec) (δ := fun _ => 0) ?_
  · simpa only [add_zero] using h
  · intro D _
    suffices hq :
        (QCHAN_SEC.comp (AC.Converter.parR QCHAN_SEC.H.iface
          ((qotp_secure.sim.comp (AC.Converter.relay idE)).comp
            (((KEY.skip (C := QSys) (Bool × Bool)).par forwardQEav).comp qotp_secure.zeta)))).q =
        (QCHAN_SEC.comp (AC.Converter.parR QCHAN_SEC.H.iface deliverQSec)).q by
      rw [AC.dist_q hq rfl, AC.dist_self]
    apply Eq.trans; · fuse_hsys [QCHAN_SEC, qotp_secure, KEY, forwardQEav]
    symm; apply Eq.trans; · fuse_hsys [QCHAN_SEC, deliverQSec]
    symm
    refine congrArg (· ≫ _) (ACLang.homOn_toConv_q ?_)
    let invB (s : qotp_secure.sim.State × QCHAN_SEC.State) : Prop :=
      !s.1.taken ∧ (s.1.passed = s.2.delivered) ∧ (s.1.passed → s.2.sent)
    refine HSystem.hom_of_inv_both _ _ invB
      ({ taken := false, passed := false }, { sent := false, delivered := false, received := false })
      (by decide) (fun s => writeP (C := QSys) s.2 Qb) ?_ ?_ ?_
    · hprog_simp [KEY.skip.init.eq_def, invB]; decide
    · hprog_simp [KEY.skip.init.eq_def]; qroute [vac1]
    · intro j q s hs
      rcases s with ⟨⟨taken, passed⟩, ⟨sent, delivered, received⟩⟩
      rcases j with (a | b) | f
      · cases a; cases q
        cases sent <;>
          (refine ⟨by hprog_simp [invB]; rcases hs with ⟨ht, hpd, hps⟩; exact ⟨ht, hpd, by simp_all⟩, ?_⟩
           hprog_simp; qroute [vac1])
      · cases b; cases q
        cases delivered <;> cases received <;>
          (refine ⟨by hprog_simp [invB]; exact hs, ?_⟩
           hprog_simp; qroute [vac1])
      · cases f; cases q
        rcases hs with ⟨ht, hpd, hps⟩
        dsimp only at ht hpd hps
        cases taken; swap; · cases ht
        subst hpd
        cases sent <;> cases passed
        · refine ⟨by hprog_simp [KEY.skip.handler.eq_def, invB]; decide, ?_⟩
          hprog_simp [KEY.skip.handler.eq_def]; qroute [vac1]
        · exact Bool.noConfusion (hps rfl)
        · refine ⟨by hprog_simp [KEY.skip.handler.eq_def, invB]; decide, ?_⟩
          hprog_simp [KEY.skip.handler.eq_def]; qroute [vac1]
        · refine ⟨by hprog_simp [KEY.skip.handler.eq_def, invB]; decide, ?_⟩
          hprog_simp [KEY.skip.handler.eq_def]; qroute [vac1]

/-- **Full Constructive Cryptography Security & Availability of the Quantum One-Time Pad (`qotp`)**:
constructs `QCHAN_SEC` from `[KEY (Bool × Bool), QCHAN_EAV]` at exact error `0`, unconditionally,
using only standard Lean axioms. -/
theorem qotp_secure_holds : qotp_secure.statement where
  availability := qotp_available
  security := qotp_secure_dist

/-- info: 'ACQComm.QOTP.qotp_secure_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms qotp_secure_holds

end ACQComm.QOTP
