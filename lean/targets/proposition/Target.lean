import Mathlib

open scoped BigOperators

abbrev GhzPhase.Basis (n : ℕ) := Fin n → Fin 2
abbrev GhzPhase.Operator (n : ℕ) := Matrix (GhzPhase.Basis n) (GhzPhase.Basis n) ℂ
abbrev GhzPhase.Point (n : ℕ) := Fin n → Fin 2 × Fin 2
abbrev GhzPhase.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

inductive GhzPhase.Pauli
  | I | X | Y | Z

def GhzPhase.pauliX : GhzPhase.QubitMatrix := !![0, 1; 1, 0]
def GhzPhase.pauliZ : GhzPhase.QubitMatrix := !![1, 0; 0, -1]

noncomputable def GhzPhase.pauliMatrix : GhzPhase.Pauli → GhzPhase.QubitMatrix
  | .I => 1
  | .X => GhzPhase.pauliX
  | .Y => Complex.I • (GhzPhase.pauliX * GhzPhase.pauliZ)
  | .Z => GhzPhase.pauliZ

/-- Matrix entries of the tensor product in the computational basis. -/
noncomputable def GhzPhase.tensor {n : ℕ}
    (A : Fin n → GhzPhase.QubitMatrix) : GhzPhase.Operator n :=
  Matrix.of fun x y => ∏ k, A k (x k) (y k)

noncomputable def GhzPhase.localPoint (a : Fin 2 × Fin 2) : GhzPhase.QubitMatrix :=
  (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ (a.2 : ℕ)) • GhzPhase.pauliMatrix .X +
    ((-1 : ℂ) ^ ((a.1 : ℕ) + (a.2 : ℕ))) • GhzPhase.pauliMatrix .Y +
    ((-1 : ℂ) ^ (a.1 : ℕ)) • GhzPhase.pauliMatrix .Z)

noncomputable def GhzPhase.phasePoint {n : ℕ} (a : GhzPhase.Point n) :
    GhzPhase.Operator n :=
  GhzPhase.tensor fun k => GhzPhase.localPoint (a k)

def GhzPhase.pauliGroup (n : ℕ) : Set (GhzPhase.Operator n) :=
  {P | ∃ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ), ∃ p : Fin n → GhzPhase.Pauli,
    P = c • GhzPhase.tensor (fun k => GhzPhase.pauliMatrix (p k))}

/-- The pure stabilizer projectors from the common +1 eigenspaces. -/
def GhzPhase.stabilizers (n : ℕ) : Set (GhzPhase.Operator n) :=
  {ρ | ∃ (S : Subgroup (Matrix.unitaryGroup (GhzPhase.Basis n) ℂ))
      (ψ : GhzPhase.Basis n → ℂ),
    (∀ g : S, (g.val.val : GhzPhase.Operator n) ∈ GhzPhase.pauliGroup n) ∧
    Nat.card S = 2 ^ n ∧
    (∀ g h : S, g * h = h * g) ∧
    (∑ x, ‖ψ x‖ ^ 2) = 1 ∧
    (∀ v : GhzPhase.Basis n → ℂ,
      (∀ g : S, Matrix.mulVec (g.val.val : GhzPhase.Operator n) v = v) ↔
        ∃ c : ℂ, v = c • ψ) ∧
    ρ = Matrix.vecMulVec ψ (star ψ)}

noncomputable def GhzPhase.wigner {n : ℕ} (ρ : GhzPhase.Operator n)
    (a : GhzPhase.Point n) : ℝ :=
  (ρ * GhzPhase.phasePoint a).trace.re / (2 : ℝ) ^ n

noncomputable def GhzPhase.distance {n : ℕ} (ρ : GhzPhase.Operator n) : ℝ :=
  Metric.infDist (WithLp.toLp 1 (GhzPhase.wigner ρ))
    (WithLp.toLp 1 '' convexHull ℝ (GhzPhase.wigner '' GhzPhase.stabilizers n))

noncomputable def GhzPhase.vector {n : ℕ} (φ : ℝ) (x : GhzPhase.Basis n) : ℂ :=
  ((if x = (fun _ => 0) then 1 else 0) +
    (if x = (fun _ => 1) then Complex.exp (Complex.I * (φ : ℂ)) else 0)) /
      (↑(Real.sqrt 2) : ℂ)

noncomputable def GhzPhase.state (n : ℕ) (φ : ℝ) : GhzPhase.Operator n :=
  Matrix.vecMulVec (GhzPhase.vector (n := n) φ) (star (GhzPhase.vector (n := n) φ))

noncomputable def GhzPhase.excess (φ : ℝ) : ℝ :=
  |Real.sin φ| + |Real.cos φ| - 1

/-- Conjecture 8.7 as printed, with the phase domain of Eq. (42). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (φ : ℝ), 0 ≤ φ → φ < 2 * Real.pi →
    GhzPhase.distance (GhzPhase.state n φ) =
      if n % 2 = 0 then 2 * GhzPhase.excess φ else GhzPhase.excess φ
