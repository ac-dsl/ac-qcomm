/-
# Quantum Teleportation (`teleport`, `teleport_secure`, `teleport_secure_holds`)

Proves exact (`0`-error, unconditional, standard Lean axioms only) Constructive Cryptography
security and availability of **Quantum Teleportation** in `ACQuantum.QSys`:

```
  [ epr : EPR_PAIR, chan : AUTH1 (Bool × Bool) ] -[ teleport, 0 ]-> qsec : QCHAN_SEC
```

Alice and Bob share one pre-shared Bell pair `|Φ⁺⟩` (`EPR_PAIR`) and a one-shot authenticated
classical channel (`AUTH1 (Bool × Bool)`) carrying 2 bits. On `A.Send q`, Alice fetches her half
`qA` of the Bell pair, performs the Bell-basis measurement `bellMeas q qA` to obtain the classical
correction `ab : Bool × Bool`, and sends `ab` over `chan`. On `B.Receive`, Bob reads `chan`; once
`some ab` arrives, he fetches his half `qB` of the Bell pair and applies the inverse Pauli
correction `unpauli ab qB` to recover `q` identically — even when `q` is arbitrarily entangled
with the distinguisher's environment.

## Proof structure

1. **Exact security (`teleport_secure_dist`, error `0`)**:
   `fuse_hsys` fuses both mixed classical/hybrid worlds into unit-free flat `HSystem`s, and a
   single `HSystem.hom_of_inv_both` simulation discharges all five ports:
   * `A.Send` collapses via `teleport_bell_case` (`ACQComm/Resources.lean`).
   * `B.Receive` collapses via `ACQuantum.Qubit.pauli_unpauli`.
   * `E.chan.Read` matches the simulator's lazy uniform draw of `ab : Bool × Bool`.
2. **Exact availability (`teleport_available`, error `0`)**:
   `teleport_secure_dist.available` + `fuse_hsys` reduces availability to a stateless projection
   from `(sim.State × QCHAN_SEC.State)` to `QCHAN_SEC.State`.
-/
import ACQComm.Resources

open AcSpec ACLang ACStd ACQuantum ACQuantum.Qubit ACQuantum.QSys ACQuantum.Route ACQComm
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

noncomputable section

namespace ACQComm.Teleport

/-! ## Protocol and Security Claim -/

model ACQuantum.QSys

set_option acspec.hybrid true

protocol teleport where
  assumes epr  : EPR_PAIR
  assumes chan : AUTH1 (Bool × Bool)
  builds  qsec : QCHAN_SEC

  converter alice at A :=
    on out.Send q =>
      (ok, qA) <- epr.Get
      when not ok:
        drop q
        drop qA
        reply out.Sent
      ab <- bellMeas q qA
      chan.Send ab
      reply out.Sent

  converter bob at B :=
    on out.Receive =>
      mab <- chan.Receive
      when mab is none:
        w <- vac1
        reply out.Got (false, w)
      (ok, qB) <- epr.Get
      when not ok:
        reply out.Got (false, qB)
      q <- unpauli (mab value) qB
      reply out.Got (true, q)

claim teleport_secure :
  [ epr : EPR_PAIR, chan : AUTH1 (Bool × Bool) ] -[ teleport, 0 ]-> qsec : QCHAN_SEC
where
  simulator sim :=
    state c : Option (Bool × Bool) := none
    on out.epr.Idle =>
      reply out.epr.Done
    on out.chan.Read =>
      sent <- qsec.Read
      when not sent:
        reply out.chan.Message none
      when c is none:
        ab <-$ uniform (Bool × Bool)
        c := some ab
        reply out.chan.Message (some ab)
      reply out.chan.Message (some (c value))
    on out.chan.Deliver =>
      qsec.Deliver
      reply out.chan.Done

/-! ## Simulation Helpers -/

private abbrev idE :
    AC.Relabel (EPR_PAIR.E.iface ⊕ᵢ (AUTH1.E (C := QSys) (Bool × Bool)).iface)
      (EPR_PAIR.E.iface ⊕ᵢ (AUTH1.E (C := QSys) (Bool × Bool)).iface) where
  f := id
  hIn _ := rfl
  hOut _ := rfl

private theorem mm_unpauli_pauli (k : Bool × Bool) (M : Matrix Qb Qb ℂ) :
    mm (unpauli k) (mm (pauli k) M) = M := by
  have h := congrArg QSys.mm (pauli_unpauli k)
  simpa [QSys.mm_comp, QSys.mm_id] using congrFun (congrArg DFunLike.coe h) M

private theorem mm_unpauli_eqToHom_pauli {X : QSys} (k : Bool × Bool)
    (h₁ : Qb = X) (h₂ : X = Qb) (M : Matrix Qb Qb ℂ) :
    mm (unpauli k) (mm (eqToHom h₂) (mm (eqToHom h₁) (mm (pauli k) M))) = M := by
  subst h₁; simp [mm_unpauli_pauli]

private theorem mm_unpauli_eqToHom1_pauli (k : Bool × Bool)
    (h : Qb = Qb) (M : Matrix Qb Qb ℂ) :
    mm (unpauli k) (mm (eqToHom h) (mm (pauli k) M)) = M := by
  simp [mm_unpauli_pauli]

private theorem mm_epr1_unitMat :
    mm epr1 unitMat =
      (1 / 2 : ℂ) • (qkron (X := Qb) (Y := Qb) (Matrix.single false false 1) (Matrix.single false false 1) +
        qkron (X := Qb) (Y := Qb) (Matrix.single false true 1) (Matrix.single false true 1) +
        qkron (X := Qb) (Y := Qb) (Matrix.single true false 1) (Matrix.single true false 1) +
        qkron (X := Qb) (Y := Qb) (Matrix.single true true 1) (Matrix.single true true 1)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [mm_epr1]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [qkron, unitMat, Matrix.kroneckerMap_apply]

private theorem qkron_add_right {A B : QSys} (M : Matrix A A ℂ) (N₁ N₂ : Matrix B B ℂ) :
    qkron M (N₁ + N₂) = qkron M N₁ + qkron M N₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [qkron, Matrix.kroneckerMap_apply, mul_add]

private theorem qkron_add_left {A B : QSys} (M₁ M₂ : Matrix A A ℂ) (N : Matrix B B ℂ) :
    qkron (M₁ + M₂) N = qkron M₁ N + qkron M₂ N := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [qkron, Matrix.kroneckerMap_apply, add_mul]

/-- Pack `(vac1, q)` into the fused real quantum state `Qb ⊗ Qb`. -/
private def packRealQ : Qb ⟶ Qb ⊗ Qb :=
  (λ_ Qb).inv ≫ (vac1 ⊗ₘ 𝟙 Qb)

/-- Pack `(vac1, vac1)` into `Qb ⊗ Qb`. -/
private def vacRealQ : 𝟙_ QSys ⟶ Qb ⊗ Qb :=
  vac1 ≫ packRealQ

private theorem teleport_bell_case_pack {D : QSys} (k : Bool × Bool → (Qb ⊗ Qb ⟶ D)) :
    AC.Register.case (L := teleport.bob.QState ⊗ 𝟙_ QSys) (R := 𝟙_ QSys ⊗ EPR_PAIR.QState)
      (((β_ Qb Qb).hom ≫ (AC.Affine.discard Qb ▷ Qb) ≫ (λ_ Qb).hom) ≫
        (ρ_ Qb).inv ≫ (Qb ◁ epr1) ≫ (α_ Qb Qb Qb).inv ≫
        (bellMeas ▷ Qb) ≫ (λ_ _).inv ≫
        ((λ_ (𝟙_ QSys)).inv ⊗ₘ (AC.reg QSys (Bool × Bool) ◁ (packRealQ ≫ (λ_ (Qb ⊗ Qb)).inv))))
      (fun ab => ((λ_ (𝟙_ QSys)).hom ⊗ₘ (λ_ (Qb ⊗ Qb)).hom) ≫ (λ_ (Qb ⊗ Qb)).hom ≫ k ab) =
    ((β_ Qb Qb).hom ≫ (AC.Affine.discard Qb ▷ Qb) ≫ (λ_ Qb).hom) ≫
      ACLang.sample (C := QSys) (Bool × Bool) (fun ab => pauli ab ≫ packRealQ ≫ k ab) := by
  rw [← teleport_bell_case (fun ab => packRealQ ≫ k ab)]
  have hctx := AC.Register.case_context (L := 𝟙_ QSys) (L' := teleport.bob.QState ⊗ 𝟙_ QSys)
    (R := Qb) (R' := 𝟙_ QSys ⊗ EPR_PAIR.QState)
    ((bellMeas ▷ Qb) ≫ (λ_ (AC.reg QSys (Bool × Bool) ⊗ Qb)).inv)
    (λ_ (𝟙_ QSys)).inv (packRealQ ≫ (λ_ (Qb ⊗ Qb)).inv)
    (fun ab => ((λ_ (𝟙_ QSys)).hom ⊗ₘ (λ_ (Qb ⊗ Qb)).hom) ≫ (λ_ (Qb ⊗ Qb)).hom ≫ k ab)
  simp only [Category.assoc] at hctx
  rw [← AC.Register.comp_case, ← AC.Register.comp_case, ← AC.Register.comp_case, ← AC.Register.comp_case]
  congr 1; congr 1; congr 1; congr 1
  rw [hctx]
  congr 1; funext ab
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Iso.inv_hom_id, Category.assoc, Category.id_comp,
    MonoidalCategory.id_tensorHom, leftUnitor_naturality_assoc]

private theorem mm_unit_endo (f : 𝟙_ QSys ⟶ 𝟙_ QSys) : mm f unitMat = unitMat := by
  have hf : f = 𝟙 (𝟙_ QSys) := (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
  rw [hf, QSys.mm_id, LinearMap.id_apply]

private theorem mm_unit_endo₂ {X : QSys} (f : 𝟙_ QSys ⟶ X) (g : X ⟶ 𝟙_ QSys) :
    mm g (mm f unitMat) = unitMat := by
  rw [← mm_comp_apply]; exact mm_unit_endo (f ≫ g)

private theorem leftUnitor_hom_qkron_unit {A : QSys} (u : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ)
    (hu : u = unitMat) (M : Matrix A A ℂ) :
    mm (λ_ A).hom (qkron u M) = M := by
  rw [hu, mm_leftUnitor_hom_apply]

private theorem rightUnitor_hom_qkron_unit {A : QSys} (u : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ)
    (hu : u = unitMat) (M : Matrix A A ℂ) :
    mm (ρ_ A).hom (qkron M u) = M := by
  rw [hu, mm_rightUnitor_hom_apply]

private theorem qkron_map_eqToHom {U X Y Z W : QSys}
    (f : Matrix Z Z ℂ →ₗ[ℂ] Matrix U U ℂ) (h₁ : X = Y) (h₂ : Y = Z) (h₃ : X = Z)
    (M : Matrix X X ℂ) (N : Matrix W W ℂ) :
    qkron (f (mm (eqToHom h₂) (mm (eqToHom h₁) M))) N = qkron (f (mm (eqToHom h₃) M)) N := by
  subst h₁; subst h₂; simp

private theorem mm_unpauli_eqToHom3_pauli {X Y : QSys} (k : Bool × Bool)
    (h₁ : Qb = X) (h₂ : X = Y) (h₃ : Y = Qb) (M : Matrix Qb Qb ℂ) :
    mm (unpauli k) (mm (eqToHom h₃) (mm (eqToHom h₂) (mm (eqToHom h₁) (mm (pauli k) M)))) = M := by
  subst h₁; subst h₂; simp [mm_unpauli_pauli]

private theorem qkron_map_eqToHom_unpauli {U X Y₁ Y₂ Z W : QSys} (k : Bool × Bool)
    (f : Matrix Z Z ℂ →ₗ[ℂ] Matrix U U ℂ)
    (h₁ : Qb = X) (h₂ : X = Z) (h₃ : Qb = Z)
    (g₁ : Qb = Y₁) (g₂ : Y₁ = Y₂) (g₃ : Y₂ = Qb)
    (M : Matrix Qb Qb ℂ) (N : Matrix W W ℂ) :
    qkron (f (mm (eqToHom h₂) (mm (eqToHom h₁) M))) N =
      qkron (f (mm (eqToHom h₃) (mm (unpauli k) (mm (eqToHom g₃) (mm (eqToHom g₂) (mm (eqToHom g₁) (mm (pauli k) M))))))) N := by
  subst h₁; subst h₂; subst g₁; subst g₂; simp [mm_unpauli_pauli]

private theorem qkron_map_eqToHom4 {U X Y₁ Y₂ Y₃ Y₄ Z W : QSys}
    (f : Matrix Z Z ℂ →ₗ[ℂ] Matrix U U ℂ)
    (h₁ : X = Y₁) (h₂ : Y₁ = Z) (g₁ : X = Y₂) (g₂ : Y₂ = Y₃) (g₃ : Y₃ = Y₄) (g₄ : Y₄ = Z)
    (M : Matrix X X ℂ) (N : Matrix W W ℂ) :
    qkron (f (mm (eqToHom h₂) (mm (eqToHom h₁) M))) N =
      qkron (f (mm (eqToHom g₄) (mm (eqToHom g₃) (mm (eqToHom g₂) (mm (eqToHom g₁) M))))) N := by
  subst h₁; subst h₂; subst g₁; subst g₂; subst g₃; simp

local macro "tele_qroute" : tactic =>
  `(tactic| (
    refine hom_ext_qbasis (A := 𝟙_ QSys ⊗ Qb) fun (_u₁, _q₁) (_u₂, _q₂) => ?_
    dsimp only [QBasis.Idx, QBasis.mat] at *
    simp only [qroute_simps, mm_unit_endo, mm_unit_endo₂,
      packRealQ, vacRealQ, vac1, mm_unpauli_pauli, mm_unpauli_eqToHom_pauli,
      mm_unpauli_eqToHom1_pauli, mm_unpauli_eqToHom3_pauli,
      QCHAN_SEC.QState, EPR_PAIR.QState,
      teleport.alice.QState, teleport.bob.QState, teleport_secure.sim.QState]))

/-- Classical state of the fused real world `EPR_PAIR.State × (Option (Bool × Bool) × Bool)`. -/
private def mkRealState (ab : Option (Bool × Bool)) (deliv recvB : Bool) :
    EPR_PAIR.State × (Option (Bool × Bool) × Bool) :=
  ({ prepared := ab.isSome, receivedA := ab.isSome, receivedB := recvB }, (ab, deliv))

/-- Reachable state invariant on `teleport_secure.sim.State × QCHAN_SEC.State`. -/
private abbrev teleInv (s : teleport_secure.sim.State × QCHAN_SEC.State) : Prop :=
  (!s.2.sent → s.1.c = none ∧ !s.2.delivered ∧ !s.2.received) ∧
  (s.2.received → s.2.delivered ∧ s.2.sent) ∧
  (s.2.delivered → s.2.sent)

/-- State simulation map from the fused ideal world (`Q = Qb`) to the fused real world (`Q = Qb ⊗ Qb`). -/
private def mapIdealToReal [CanHold QSys (EPR_PAIR.State × (Option (Bool × Bool) × Bool))]
    (s : teleport_secure.sim.State × QCHAN_SEC.State) :
    Qb ⟶ AC.reg QSys (EPR_PAIR.State × (Option (Bool × Bool) × Bool)) ⊗ (Qb ⊗ Qb) :=
  if !s.2.sent then
    AC.Affine.discard Qb ≫ vacRealQ ≫
      writeP (C := QSys) (mkRealState none false false) (Qb ⊗ Qb)
  else
    let qmap (ab : Bool × Bool) : Qb ⟶ Qb ⊗ Qb :=
      if s.2.received then AC.Affine.discard Qb ≫ vacRealQ
      else pauli ab ≫ packRealQ
    match s.1.c with
    | some ab =>
      qmap ab ≫ writeP (C := QSys) (mkRealState (some ab) s.2.delivered s.2.received) (Qb ⊗ Qb)
    | none =>
      ACLang.sample (C := QSys) (Bool × Bool) fun ab =>
        qmap ab ≫ writeP (C := QSys) (mkRealState (some ab) s.2.delivered s.2.received) (Qb ⊗ Qb)

/-! ## Security (`teleport_secure_dist`) -/

set_option maxHeartbeats 800000 in
/-- **Exact `0`-error Constructive Cryptography security of Quantum Teleportation** against all
quantum distinguishers. -/
theorem teleport_secure_dist :
    AC.Secure Set.univ (EPR_PAIR.pair (AUTH1 (C := QSys) (Bool × Bool))) teleport QCHAN_SEC
      (teleport_secure.sim.comp (AC.Converter.relay idE)) (fun _ => 0) := by
  intro D _
  suffices hq :
      (QCHAN_SEC.comp (AC.Converter.parR QCHAN_SEC.H.iface
        (teleport_secure.sim.comp (AC.Converter.relay idE)))).q =
      ((EPR_PAIR.pair (AUTH1 (C := QSys) (Bool × Bool))).comp
        (teleport.parL (EPR_PAIR.E.iface ⊕ᵢ (AUTH1.E (C := QSys) (Bool × Bool)).iface))).q by
    rw [AC.dist_q hq rfl, AC.dist_self]
  apply Eq.trans; · fuse_hsys [QCHAN_SEC, teleport_secure]
  symm; apply Eq.trans; · fuse_hsys [EPR_PAIR, AUTH1, teleport]
  symm
  refine congrArg (· ≫ _) (ACLang.homOn_toConv_q ?_)
  refine HSystem.hom_of_inv_both _ _ teleInv
    ({ c := none }, { sent := false, delivered := false, received := false })
    (by decide)
    mapIdealToReal ?_ ?_ ?_
  · hprog_simp [teleInv]; decide
  · hprog_simp [AUTH1.init.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    qroute [packRealQ, vacRealQ, vac1]
  · intro j q s hs
    rcases s with ⟨⟨c⟩, ⟨sent, delivered, received⟩⟩
    rcases j with (a | b) | (e | e')
    · -- `A.Send`
      cases a; cases q
      rcases hs with ⟨hns, hrec, hdel⟩
      cases sent
      · have h1 := hns rfl
        have hc := h1.1; have hdel0 := h1.2.1; have hrec0 := h1.2.2
        cases c; swap; · cases hc
        cases delivered; swap; · cases hdel0
        cases received; swap; · cases hrec0
        refine ⟨by hprog_simp [teleInv]; decide, ?_⟩
        hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        let k : Bool × Bool →
            (Qb ⊗ Qb ⟶ packQ Unit none ⊗ (AC.reg QSys (EPR_PAIR.State × (Option (Bool × Bool) × Bool)) ⊗ (Qb ⊗ Qb))) :=
          fun ab => (λ_ (Qb ⊗ Qb)).inv ≫ (writeQ (C := QSys) () none ⊗ₘ
            writeP (C := QSys) (mkRealState (some ab) false false) (Qb ⊗ Qb))
        trans (((β_ Qb Qb).hom ≫ (AC.Affine.discard Qb ▷ Qb) ≫ (λ_ Qb).hom) ≫
          ACLang.sample (C := QSys) (Bool × Bool) (fun ab => pauli ab ≫ packRealQ ≫ k ab))
        · simp only [comp_sample_hom]
          refine sample_congr fun ab => ?_
          refine hom_ext_qbasis (A := Qb ⊗ Qb) fun (p₁, q₁) (p₂, q₂) => ?_
          simp only [QBasis.mat, qroute_simps, k, packRealQ, vac1, mkRealState, Option.isSome_some,
            QCHAN_SEC.QState, EPR_PAIR.QState, teleport_secure.sim.QState]
        · refine (teleport_bell_case_pack k).symm.trans ?_
          conv_rhs => simp only [← Category.assoc, AC.Register.comp_case]
          refine congrArg₂ (AC.Register.case (L := teleport.bob.QState ⊗ 𝟙_ QSys)
            (R := 𝟙_ QSys ⊗ EPR_PAIR.QState)) ?_ ?_
          · refine hom_ext_qbasis (A := Qb ⊗ Qb) fun (p₁, q₁) (p₂, q₂) => ?_
            dsimp only [QBasis.Idx, QBasis.mat] at p₁ p₂ q₁ q₂ ⊢
            simp only [qroute_simps, packRealQ, vacRealQ, vac1,
              mm_epr1_unitMat, qkron_add_right, qkron_add_left, map_add, smul_add, smul_smul,
              QCHAN_SEC.QState, EPR_PAIR.QState, teleport.alice.QState, teleport.bob.QState]
            conv_lhs =>
              rw [qkron_add_right, qkron_add_right, qkron_add_right]
              simp only [map_add]
              rw [qkron_add_right, qkron_add_right, qkron_add_right]
              rw [qkron_smul, qkron_smul, qkron_smul, qkron_smul]
              simp only [qroute_simps, map_smul, smul_add, smul_smul]
          · funext ab
            refine hom_ext_qbasis (A := (𝟙_ QSys ⊗ 𝟙_ QSys) ⊗ (𝟙_ QSys ⊗ (Qb ⊗ Qb)))
              fun ((u₁, u₂), (u₃, p₁, q₁)) ((v₁, v₂), (v₃, p₂, q₂)) => ?_
            simp only [QBasis.mat, qroute_simps, k, mkRealState,
              Option.isSome_some, EPR_PAIR.QState, teleport.alice.QState, teleport.bob.QState]
      · -- `sent = true`
        cases c <;> cases received <;>
          (refine ⟨by hprog_simp; exact ⟨hns, hrec, hdel⟩, ?_⟩
           hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
           try (refine sample_congr fun ab => ?_; try hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
           refine hom_ext_qbasis (A := Qb ⊗ Qb) fun (p₁, q₁) (p₂, q₂) => ?_
           simp only [QBasis.mat, qroute_simps, packRealQ, vacRealQ, vac1,
             QCHAN_SEC.QState, EPR_PAIR.QState, teleport.alice.QState, teleport.bob.QState,
             teleport_secure.sim.QState]
           try (congr 1; ring1))
    · -- `B.Receive`
      cases b; cases q
      rcases hs with ⟨hns, hrec, hdel⟩
      cases sent
      · have h1 := hns rfl
        have hc := h1.1; have hdel0 := h1.2.1; have hrec0 := h1.2.2
        cases c; swap; · cases hc
        cases delivered; swap; · cases hdel0
        cases received; swap; · cases hrec0
        refine ⟨by hprog_simp [teleInv]; decide, ?_⟩
        hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        tele_qroute
      · cases delivered
        · cases received; swap; · exfalso; exact Bool.noConfusion (hrec rfl).1
          cases c <;>
            (refine ⟨by hprog_simp [teleInv]; simp, ?_⟩
             hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
             try (refine sample_congr fun ab => ?_; try hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
             tele_qroute)
        · cases received
          · cases c <;>
              (refine ⟨by hprog_simp [teleInv]; simp, ?_⟩
               hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
               try (refine sample_congr fun ab => ?_; try hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
               tele_qroute)
          · cases c <;>
              (refine ⟨by hprog_simp [teleInv]; simp, ?_⟩
               hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
               try (refine sample_congr fun ab => ?_; try hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
               tele_qroute)
    · -- `E.epr.Idle`
      cases e; cases q
      rcases hs with ⟨hns, hrec, hdel⟩
      cases sent
      · have h1 := hns rfl
        have hc := h1.1; have hdel0 := h1.2.1; have hrec0 := h1.2.2
        cases c; swap; · cases hc
        cases delivered; swap; · cases hdel0
        cases received; swap; · cases hrec0
        refine ⟨by hprog_simp [teleInv]; decide, ?_⟩
        hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        tele_qroute
      · cases c <;> cases received <;>
          (refine ⟨by hprog_simp; exact ⟨hns, hrec, hdel⟩, ?_⟩
           hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
           try (refine sample_congr fun ab => ?_; try hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
           tele_qroute)
    · cases e'
      · -- `E.chan.Read`
        cases q
        rcases hs with ⟨hns, hrec, hdel⟩
        cases sent
        · have h1 := hns rfl
          have hc := h1.1; have hdel0 := h1.2.1; have hrec0 := h1.2.2
          cases c; swap; · cases hc
          cases delivered; swap; · cases hdel0
          cases received; swap; · cases hrec0
          refine ⟨by hprog_simp [teleInv]; decide, ?_⟩
          hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          tele_qroute
        · cases c <;> cases received <;>
            (refine ⟨by hprog_simp [teleInv]; (try intro _); simp; try exact (hrec rfl).1, ?_⟩
             hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
             try (refine sample_congr fun ab => ?_; try hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
             tele_qroute)
      · -- `E.chan.Deliver`
        cases q
        rcases hs with ⟨hns, hrec, hdel⟩
        cases sent
        · have h1 := hns rfl
          have hc := h1.1; have hdel0 := h1.2.1; have hrec0 := h1.2.2
          cases c; swap; · cases hc
          cases delivered; swap; · cases hdel0
          cases received; swap; · cases hrec0
          refine ⟨by hprog_simp [teleInv]; decide, ?_⟩
          hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          tele_qroute
        · cases c <;> cases received <;>
            (refine ⟨by hprog_simp; exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, ?_⟩
             hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
             try (refine sample_congr fun ab => ?_; try hprog_simp [AUTH1.handler.eq_def, mapIdealToReal, mkRealState, ACLang.flatValsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
             tele_qroute)

/-! ## Availability (`teleport_available`) and Headline Theorem (`teleport_secure_holds`) -/

set_option maxHeartbeats 400000 in
/-- **Exact `0`-error availability of Quantum Teleportation**. -/
theorem teleport_available :
    AC.Available Set.univ (EPR_PAIR.pair (AUTH1 (C := QSys) (Bool × Bool))) teleport QCHAN_SEC
      ((skipEPR.par (deliver1 (C := QSys) (Bool × Bool))).comp teleport_secure.zeta)
      deliverQSec (fun _ => 0) := by
  have h := teleport_secure_dist.available (𝒟a := Set.univ)
    (βR := (skipEPR.par (deliver1 (C := QSys) (Bool × Bool))).comp teleport_secure.zeta)
    (βF := deliverQSec) (δ := fun _ => 0) ?_
  · simpa only [add_zero] using h
  · intro D _
    suffices hq :
        (QCHAN_SEC.comp (AC.Converter.parR QCHAN_SEC.H.iface
          ((teleport_secure.sim.comp (AC.Converter.relay idE)).comp
            ((skipEPR.par (deliver1 (C := QSys) (Bool × Bool))).comp teleport_secure.zeta)))).q =
        (QCHAN_SEC.comp (AC.Converter.parR QCHAN_SEC.H.iface deliverQSec)).q by
      rw [AC.dist_q hq rfl, AC.dist_self]
    apply Eq.trans; · fuse_hsys [QCHAN_SEC, teleport_secure, skipEPR, deliver1]
    symm; apply Eq.trans; · fuse_hsys [QCHAN_SEC, deliverQSec]
    symm
    refine congrArg (· ≫ _) (ACLang.hom_toConv_q ?_)
    refine HSystem.hom_of_ports _ _ (fun s => writeP (C := QSys) s.2 Qb) ?_ ?_
    · hprog_simp [deliver1.init.eq_def]
      try qroute [vac1]
    · intro j q s
      rcases s with ⟨⟨c⟩, ⟨sent, delivered, received⟩⟩
      rcases j with (a | b) | f
      · cases a; cases q
        cases sent <;>
          (hprog_simp [deliver1.handler.eq_def]; try qroute [vac1])
      · cases b; cases q
        cases delivered <;> cases received <;>
          (hprog_simp [deliver1.handler.eq_def]; try qroute [vac1])
      · cases f; cases q
        cases sent <;> cases delivered <;>
          (hprog_simp [deliver1.handler.eq_def]; try qroute [vac1])

/-- **Full Constructive Cryptography Security & Availability of Quantum Teleportation (`teleport`)**:
constructs `QCHAN_SEC` from `[EPR_PAIR, AUTH1 (Bool × Bool)]` at exact error `0`, unconditionally,
using only standard Lean axioms. -/
theorem teleport_secure_holds : teleport_secure.statement where
  availability := teleport_available
  security := teleport_secure_dist

/-- info: 'ACQComm.Teleport.teleport_secure_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms teleport_secure_holds

end ACQComm.Teleport
