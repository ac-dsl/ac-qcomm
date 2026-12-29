/-
# Quantum communication primitives and resources (`QCHAN_SEC`, `QCHAN_EAV`, `EPR_PAIR`)

Defines the single-qubit Bell pair `epr1` (`|Φ⁺⟩`), the Bell-basis measurement `bellMeas`, the
exact teleportation identity `teleport_bell_case`, and the three shared hybrid resources in
`ACQuantum.QSys`:

* **`QCHAN_SEC`** (with benign blocker `deliverQSec`): one-shot secure (confidential and
  authenticated) single-qubit quantum channel. Eve learns only whether Alice sent a qubit and
  controls whether/when Bob receives it.
* **`QCHAN_EAV`** (with benign blocker `forwardQEav`): one-shot eavesdropped single-qubit quantum
  channel. Eve can either `Take` Alice's qubit (intercepting/dropping it) or `Pass` it untouched
  to Bob.
* **`EPR_PAIR`** (with benign blocker `skipEPR`): one-shot pre-shared honest Bell pair `|Φ⁺⟩`.
  Alice and Bob each fetch their half once; Eve has only a no-op `Idle` port.
-/
import ACLang
import ACStd
import ACQuantum
import ACQuantum.Route

open AcSpec ACLang ACStd ACQuantum ACQuantum.Qubit ACQuantum.QSys
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

noncomputable section

namespace ACQComm

/-! ## Single-qubit vacuum, Bell pair `|Φ⁺⟩`, and Bell-basis measurement -/

/-- A single qubit in `|0⟩`: what an empty wire or inbox holds. -/
def vac1 : 𝟙_ QSys ⟶ Qb := AC.Register.point false

/-- The single-qubit Bell ket `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` on `Qb ⊗ Qb`. -/
def eprKet1 : Matrix (Qb ⊗ Qb : QSys) (𝟙_ QSys) ℂ :=
  fun (a, b) _ => if a = b then ((Real.sqrt 2)⁻¹ : ℝ) else 0

theorem sum_reg_bp (f : (AC.reg QSys (Bool × Bool) : QSys) → ℂ) :
    ∑ x, f x = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  rw [show (Finset.univ : Finset (AC.reg QSys (Bool × Bool) : QSys)) =
      {(true, true), (true, false), (false, true), (false, false)} by
    ext ⟨x, y⟩; cases x <;> cases y <;> simp]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> cases h),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> cases h),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; rintro h; cases h),
    Finset.sum_singleton]
  ring

theorem sum_qb2 (f : (Qb ⊗ Qb : QSys) → ℂ) :
    ∑ x, f x = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  rw [show (Finset.univ : Finset (Qb ⊗ Qb : QSys)) =
      {(true, true), (true, false), (false, true), (false, false)} by
    ext ⟨x, y⟩; cases x <;> cases y <;> simp]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> cases h),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> cases h),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; rintro h; cases h),
    Finset.sum_singleton]
  ring

theorem eprKet1_isometry : eprKet1ᴴ * eprKet1 = 1 := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, eprKet1, Matrix.one_apply, ite_true,
    sum_qb2, Complex.star_def]
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := inv_sqrt_sq
  simp
  linear_combination (2 : ℂ) * h2

/-- Preparing a single Bell pair `|Φ⁺⟩` on `Qb ⊗ Qb`. -/
def epr1 : 𝟙_ QSys ⟶ Qb ⊗ Qb where
  toLinearMap := MatrixMap.conj eprKet1
  cp := MatrixMap.conj_isCompletelyPositive _
  TP M := by
    change (eprKet1 * M * eprKet1ᴴ).trace = M.trace
    rw [Matrix.trace_mul_cycle, eprKet1_isometry, Matrix.one_mul]

theorem mm_epr1 (M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) (a b a' b' : Bool) :
    QSys.mm epr1 M (a, b) (a', b') =
      if a = b ∧ a' = b' then (1 / 2 : ℂ) * M PUnit.unit PUnit.unit else 0 := by
  change (eprKet1 * M * eprKet1ᴴ) (a, b) (a', b') = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, eprKet1, Fintype.sum_unique,
    Complex.star_def, apply_ite star, star_zero, Complex.conj_ofReal]
  have hdef : (default : (𝟙_ QSys).carrier) = PUnit.unit := rfl
  simp only [hdef]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> simp [h1, h2]
  rw [mul_right_comm, inv_sqrt_sq, one_div]

/-- The 4×4 Bell-basis unitary `Qb ⊗ Qb → AC.reg QSys (Bool × Bool)`, ordering the outcome as
`(b, a)` where `b` is the `X`-correction bit and `a` is the `Z`-correction bit:
`bellMat (b, a) (x, y) = δ_{y, x ⊕ b} · (-1)^{a ∧ x} / √2`. -/
def bellMat : Matrix (AC.reg QSys (Bool × Bool) : QSys) (Qb ⊗ Qb : QSys) ℂ :=
  fun (b, a) (x, y) =>
    if y = xor x b then ((Real.sqrt 2)⁻¹ : ℝ) * (if a && x then -1 else 1) else 0

theorem bellMat_isometry : bellMatᴴ * bellMat = 1 := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellMat, Matrix.one_apply,
    sum_reg_bp, Complex.star_def]
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := inv_sqrt_sq
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp <;>
    linear_combination (2 : ℂ) * h2

/-- Bell-basis measurement on two qubits, returning the classical Pauli correction `(b, a)`. -/
def bellMeas : Qb ⊗ Qb ⟶ AC.reg QSys (Bool × Bool) where
  toLinearMap := MatrixMap.conj bellMat
  cp := MatrixMap.conj_isCompletelyPositive _
  TP M := by
    change (bellMat * M * bellMatᴴ).trace = M.trace
    rw [Matrix.trace_mul_cycle, bellMat_isometry, Matrix.one_mul]

theorem mm_bellMeas (M : Matrix (Qb ⊗ Qb : QSys) (Qb ⊗ Qb : QSys) ℂ) :
    QSys.mm bellMeas M = bellMat * M * bellMatᴴ := rfl

/-- **Exact Quantum Teleportation Identity**:
for ANY input qubit `Qb` (possibly entangled with an arbitrary external system!) and ANY
continuation `k : Bool × Bool → (Qb ⟶ D)`, preparing `epr1`, running `bellMeas` on `(q, qA)` to
obtain `ab`, and continuing with `k ab` on `qB` is **identically equal** to sampling `ab`
uniformly at random, applying `pauli ab` to `q`, and continuing with `k ab`. -/
theorem teleport_bell_case {D : QSys} (k : Bool × Bool → (Qb ⟶ D)) :
    (ρ_ Qb).inv ≫ (Qb ◁ epr1) ≫ (α_ Qb Qb Qb).inv ≫
      AC.Register.case (L := 𝟙_ QSys) (R := Qb)
        ((bellMeas ▷ Qb) ≫ (λ_ _).inv)
        (fun ab => (λ_ Qb).hom ≫ k ab) =
    ACLang.sample (C := QSys) (Bool × Bool) (fun ab => pauli ab ≫ k ab) := by
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun i j => ?_
  let M : Matrix Qb Qb ℂ := single i j 1
  have hlhs : QSys.mm ((ρ_ Qb).inv ≫ (Qb ◁ epr1) ≫ (α_ Qb Qb Qb).inv ≫
      AC.Register.case (L := 𝟙_ QSys) (R := Qb)
        ((bellMeas ▷ Qb) ≫ (λ_ _).inv)
        (fun ab => (λ_ Qb).hom ≫ k ab)) M =
      ∑ ab : Bool × Bool, QSys.mm (k ab) (QSys.mm (λ_ Qb).hom
        (QSys.select (L := 𝟙_ QSys) (R := Qb) ab
          (QSys.mm (λ_ _).inv
            (QSys.mm (bellMeas ▷ Qb)
              (QSys.mm (α_ Qb Qb Qb).inv
                (QSys.mm (Qb ◁ epr1) (QSys.mm (ρ_ Qb).inv M))))))) := by
    simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
      LinearMap.sum_apply]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hrhs : QSys.mm (ACLang.sample (C := QSys) (Bool × Bool) (fun ab => pauli ab ≫ k ab)) M =
      ∑ ab : Bool × Bool, (1 / 4 : ℂ) • QSys.mm (k ab) (QSys.mm (pauli ab) M) := by
    rw [QSys.mm_sample]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, QSys.mm_comp, LinearMap.comp_apply,
      QSys.invCard, Fintype.card_prod, card_bool_any]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    congr 1; norm_num
  rw [hlhs, hrhs]
  -- Expand `epr1` as a sum of elementary Kronecker products `single a a' 1 ⊗ₖ single a a' 1`
  have hepr_sum : QSys.mm epr1 (single PUnit.unit PUnit.unit (1 : ℂ)) =
      ∑ a : Qb, ∑ a' : Qb, (1 / 2 : ℂ) •
        ((single a a' (1 : ℂ) : Matrix Qb Qb ℂ) ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ)) := by
    ext ⟨u, v⟩ ⟨u', v'⟩
    rw [mm_epr1]
    simp only [Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, kroneckerMap_apply, sum_qb]
    cases u <;> cases v <;> cases u' <;> cases v' <;> simp
  have hstep : QSys.mm (bellMeas ▷ Qb)
      (QSys.mm (α_ Qb Qb Qb).inv (QSys.mm (Qb ◁ epr1) (QSys.mm (ρ_ Qb).inv M))) =
      ∑ a : Qb, ∑ a' : Qb, (1 / 2 : ℂ) •
        (QSys.mm bellMeas (M ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ)) ⊗ₖ
          (single a a' (1 : ℂ) : Matrix Qb Qb ℂ)) := by
    have hρ : QSys.mm (ρ_ Qb).inv M = M ⊗ₖ (single PUnit.unit PUnit.unit (1 : ℂ)) := by
      ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
      simp [QSys.mm_rightUnitor_inv, kroneckerMap_apply, M, Matrix.single_apply]
    rw [hρ, QSys.mm_whiskerLeft, kron_map_of_kron_state, hepr_sum]
    simp only [MatrixMap.id, LinearMap.id_apply]
    have hlin : (M ⊗ₖ ∑ a : Qb, ∑ a' : Qb, (1 / 2 : ℂ) •
          ((single a a' (1 : ℂ) : Matrix Qb Qb ℂ) ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ))) =
        ∑ a : Qb, ∑ a' : Qb, (1 / 2 : ℂ) •
          (M ⊗ₖ ((single a a' (1 : ℂ) : Matrix Qb Qb ℂ) ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ))) := by
      ext ⟨x, y, z⟩ ⟨x', y', z'⟩
      simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum, mul_left_comm]
    rw [hlin, map_sum]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    congr 1
    have hassoc : QSys.mm (α_ Qb Qb Qb).inv
        (M ⊗ₖ ((single a a' (1 : ℂ) : Matrix Qb Qb ℂ) ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ))) =
        (M ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ)) ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ) := by
      ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
      simp [QSys.mm_associator_inv, kroneckerMap_apply, mul_assoc]
    rw [hassoc, QSys.mm_whiskerRight, kron_map_of_kron_state]
    rfl
  rw [hstep]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← LinearMap.map_smul]
  congr 1
  ext p q
  have hbell_single : ∀ (a a' : Qb),
      QSys.mm bellMeas (M ⊗ₖ (single a a' (1 : ℂ) : Matrix Qb Qb ℂ)) ab ab =
        bellMat ab (i, a) * star (bellMat ab (j, a')) := by
    intro a a'
    rw [mm_bellMeas]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
      Matrix.single_apply, M, sum_qb2]
    cases i <;> cases j <;> cases a <;> cases a' <;> simp
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    QSys.mm_leftUnitor_hom, QSys.mm_leftUnitor_inv, QSys.select, MatrixMap.submatrix,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Equiv.punitProd_apply,
    Equiv.punitProd_symm_apply, kroneckerMap_apply, hbell_single]
  rw [Finset.sum_eq_single p (fun a _ ha => by
    refine Finset.sum_eq_zero fun a' _ => ?_
    simp [ha]) (by simp)]
  rw [Finset.sum_eq_single q (fun a' _ ha' => by
    simp [ha']) (by simp)]
  simp only [Matrix.single_apply]
  rcases ab with ⟨b, a⟩
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := inv_sqrt_sq
  have hpauli : QSys.mm (pauli (b, a)) M p q =
      (if p = xor i b then (if a && i then -1 else 1) else 0) *
      (if q = xor j b then (if a && j then -1 else 1) else 0) := by
    cases b <;> cases a <;>
      simp [pauli, xU, zU, xmat, zmat, mm_unitary, QSys.mm_comp, QSys.mm_id,
        Matrix.mul_apply, Matrix.conjTranspose_apply, sum_qb, M, Matrix.single_apply] <;>
      cases i <;> cases j <;> cases p <;> cases q <;> simp
  rw [hpauli]
  simp only [bellMat, Complex.star_def, apply_ite star, star_zero, star_mul', Complex.conj_ofReal]
  cases b <;> cases a <;> cases i <;> cases j <;> cases p <;> cases q <;> simp <;>
    linear_combination (1 / 2 : ℂ) * h2

/-! ## Shared hybrid resources (`QCHAN_SEC`, `QCHAN_EAV`, `EPR_PAIR`) -/

model ACQuantum.QSys

set_option acspec.hybrid true

-- One-shot secure (confidential and authenticated) single-qubit quantum channel.
-- Eve learns only whether Alice sent a qubit (`Read => Seen Bool`) and controls delivery (`Deliver`).
resource QCHAN_SEC where
  interface A : Send Qb => Sent
  interface B : Receive => Got (Bool × Qb)
  interface E
    Read    => Seen Bool
    Deliver => Done

  state sent      : Bool := false
  state delivered : Bool := false
  state received  : Bool := false
  state buf       : Qb   := vac1

  rule send: on A.Send q requires not sent do
    drop buf
    buf := q
    sent := true
    reply A.Sent
  rule sendAgain: on A.Send q do
    drop q
    reply A.Sent
  rule read: on E.Read do
    reply E.Seen sent
  rule deliver: on E.Deliver do
    delivered := delivered || sent
    reply E.Done
  rule receive: on B.Receive requires delivered and not received do
    received := true
    fresh <- vac1
    let q := buf
    buf := fresh
    reply B.Got (true, q)
  rule receiveNothing: on B.Receive do
    q <- vac1
    reply B.Got (false, q)

-- Nobody attacking: a flush delivers Alice's qubit to Bob.
blocking deliverQSec for E of QCHAN_SEC :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

-- One-shot eavesdropped single-qubit quantum channel.
-- Eve can either `Take` Alice's qubit (intercepting/dropping it) or `Pass` it untouched to Bob.
resource QCHAN_EAV where
  interface A : Send Qb => Sent
  interface B : Receive => Got (Bool × Qb)
  interface E
    Take => Taken (Bool × Qb)
    Pass => Done

  state sent     : Bool := false
  state taken    : Bool := false
  state passed   : Bool := false
  state received : Bool := false
  state wire     : Qb   := vac1

  rule send: on A.Send q requires not sent do
    drop wire
    wire := q
    sent := true
    reply A.Sent
  rule sendAgain: on A.Send q do
    drop q
    reply A.Sent
  rule take: on E.Take requires sent and not taken and not passed do
    taken := true
    fresh <- vac1
    let w := wire
    wire := fresh
    reply E.Taken (true, w)
  rule takeNothing: on E.Take do
    w <- vac1
    reply E.Taken (false, w)
  rule pass: on E.Pass requires sent and not taken and not passed do
    passed := true
    reply E.Done
  rule passNothing: on E.Pass do
    reply E.Done
  rule receive: on B.Receive requires passed and not received do
    received := true
    fresh <- vac1
    let q := wire
    wire := fresh
    reply B.Got (true, q)
  rule receiveNothing: on B.Receive do
    q <- vac1
    reply B.Got (false, q)

-- Nobody attacking: Eve passes Alice's qubit on to Bob, untouched.
blocking forwardQEav for E of QCHAN_EAV :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

-- One-shot pre-shared honest Bell pair `|Φ⁺⟩`.
-- Prepared lazily on first access; Alice and Bob each fetch their half once; Eve has only a no-op.
resource EPR_PAIR where
  interface A : Get => Got (Bool × Qb)
  interface B : Get => Got (Bool × Qb)
  interface E : Idle => Done

  state prepared  : Bool := false
  state receivedA : Bool := false
  state receivedB : Bool := false
  state qA        : Qb   := vac1
  state qB        : Qb   := vac1

  rule getA_first: on A.Get requires not prepared do
    drop qA
    drop qB
    (a, b) <- epr1
    prepared := true
    receivedA := true
    qB := b
    fresh <- vac1
    qA := fresh
    reply A.Got (true, a)
  rule getA_ready: on A.Get requires prepared and not receivedA do
    receivedA := true
    fresh <- vac1
    let a := qA
    qA := fresh
    reply A.Got (true, a)
  rule getA_again: on A.Get do
    a <- vac1
    reply A.Got (false, a)
  rule getB_first: on B.Get requires not prepared do
    drop qA
    drop qB
    (a, b) <- epr1
    prepared := true
    receivedB := true
    qA := a
    fresh <- vac1
    qB := fresh
    reply B.Got (true, b)
  rule getB_ready: on B.Get requires prepared and not receivedB do
    receivedB := true
    fresh <- vac1
    let b := qB
    qB := fresh
    reply B.Got (true, b)
  rule getB_again: on B.Get do
    b <- vac1
    reply B.Got (false, b)
  rule idle: on E.Idle do
    reply E.Done

-- Nobody attacking: no-op on `EPR_PAIR`.
blocking skipEPR for E of EPR_PAIR :=
  interface out : Flush => Done
  on out.Flush =>
    E.Idle
    reply out.Done

end ACQComm
