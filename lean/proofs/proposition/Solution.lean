import Target

open scoped BigOperators

private abbrev B := GhzPhase.Basis 2
private abbrev M := GhzPhase.Operator 2
private abbrev U := Matrix.unitaryGroup B ℂ

private def v00 : B := ![0, 0]
private def v01 : B := ![0, 1]
private def v10 : B := ![1, 0]
private def v11 : B := ![1, 1]

private theorem all_basis (v : B) : v = v00 ∨ v = v01 ∨ v = v10 ∨ v = v11 := by
  have eta : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← eta]
  revert eta
  generalize v 0 = x
  generalize v 1 = y
  intro _
  fin_cases x <;> fin_cases y <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))

private theorem sum_basis {A : Type} [AddCommMonoid A] (f : B → A) :
    ∑ v, f v = f v00 + f v01 + f v10 + f v11 := by
  classical
  have hs : (Finset.univ : Finset B) = {v00, v01, v10, v11} := by
    ext x
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact all_basis x
  have h0 : v00 ∉ ({v01, v10, v11} : Finset B) := by decide
  have h1 : v01 ∉ ({v10, v11} : Finset B) := by decide
  have h2 : v10 ∉ ({v11} : Finset B) := by decide
  rw [hs, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ac_rfl

private noncomputable def bellX : M := GhzPhase.tensor fun _ => GhzPhase.pauliX
private noncomputable def bellZ : M := GhzPhase.tensor fun _ => GhzPhase.pauliZ

private theorem bell_matrices :
    bellX * star bellX = 1 ∧ bellZ * star bellZ = 1 ∧
    bellX * bellX = 1 ∧ bellZ * bellZ = 1 ∧
    bellX * bellZ = bellZ * bellX := by
  constructor
  · ext x y
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      norm_num [bellX, GhzPhase.tensor, GhzPhase.pauliX, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply,
        sum_basis, Fin.prod_univ_two, v00, v01, v10, v11] <;>
      first | decide | rw [if_neg (by decide)]
  constructor
  · ext x y
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      norm_num [bellZ, GhzPhase.tensor, GhzPhase.pauliZ, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply,
        sum_basis, Fin.prod_univ_two, v00, v01, v10, v11] <;>
      first | decide | rw [if_neg (by decide)]
  constructor
  · ext x y
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      norm_num [bellX, GhzPhase.tensor, GhzPhase.pauliX, Matrix.mul_apply,
        Matrix.one_apply, sum_basis, Fin.prod_univ_two, v00, v01, v10, v11] <;>
      first | decide | rw [if_neg (by decide)]
  constructor
  · ext x y
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      norm_num [bellZ, GhzPhase.tensor, GhzPhase.pauliZ, Matrix.mul_apply,
        Matrix.one_apply, sum_basis, Fin.prod_univ_two, v00, v01, v10, v11] <;>
      first | decide | rw [if_neg (by decide)]
  · ext x y
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      norm_num [bellX, bellZ, GhzPhase.tensor, GhzPhase.pauliX, GhzPhase.pauliZ,
        Matrix.mul_apply, sum_basis, Fin.prod_univ_two, v00, v01, v10, v11]

private noncomputable def ux : U := ⟨bellX, Matrix.mem_unitaryGroup_iff.mpr bell_matrices.1⟩
private noncomputable def uz : U := ⟨bellZ, Matrix.mem_unitaryGroup_iff.mpr bell_matrices.2.1⟩

private theorem ux_sq : ux * ux = 1 := Subtype.ext bell_matrices.2.2.1
private theorem uz_sq : uz * uz = 1 := Subtype.ext bell_matrices.2.2.2.1
private theorem ux_uz : ux * uz = uz * ux := Subtype.ext bell_matrices.2.2.2.2

private theorem ux_inv : ux⁻¹ = ux := inv_eq_of_mul_eq_one_right ux_sq
private theorem uz_inv : uz⁻¹ = uz := inv_eq_of_mul_eq_one_right uz_sq

private theorem ux_xz : ux * (ux * uz) = uz := by rw [← mul_assoc, ux_sq, one_mul]
private theorem xz_uz : ux * uz * uz = ux := by rw [mul_assoc, uz_sq, mul_one]
private theorem uz_xz : uz * (ux * uz) = ux := by rw [← mul_assoc, ← ux_uz, xz_uz]
private theorem xz_ux : ux * uz * ux = uz := by rw [ux_uz, mul_assoc, ux_sq, mul_one]
private theorem xz_sq : (ux * uz) * (ux * uz) = 1 := by rw [← mul_assoc, xz_ux, uz_sq]

private noncomputable def bellGroup : Subgroup U where
  carrier := {g | g = 1 ∨ g = ux ∨ g = uz ∨ g = ux * uz}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    change a = 1 ∨ a = ux ∨ a = uz ∨ a = ux * uz at ha
    change b = 1 ∨ b = ux ∨ b = uz ∨ b = ux * uz at hb
    change a * b = 1 ∨ a * b = ux ∨ a * b = uz ∨ a * b = ux * uz
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, ux_sq, uz_sq, ux_xz, xz_uz, uz_xz, xz_ux, xz_sq, ← ux_uz,
        or_true, true_or]
  inv_mem' := by
    intro a ha
    change a = 1 ∨ a = ux ∨ a = uz ∨ a = ux * uz at ha
    change a⁻¹ = 1 ∨ a⁻¹ = ux ∨ a⁻¹ = uz ∨ a⁻¹ = ux * uz
    rcases ha with rfl | rfl | rfl | rfl <;>
      simp only [inv_one, ux_inv, uz_inv, inv_eq_of_mul_eq_one_right xz_sq, or_true, true_or]

private theorem bell_comm (g h : bellGroup) : g * h = h * g := by
  apply Subtype.ext
  have hg : g.val = 1 ∨ g.val = ux ∨ g.val = uz ∨ g.val = ux * uz := g.property
  have hh : h.val = 1 ∨ h.val = ux ∨ h.val = uz ∨ h.val = ux * uz := h.property
  change g.val * h.val = h.val * g.val
  rcases hg with hg | hg | hg | hg <;> rcases hh with hh | hh | hh | hh <;>
    rw [hg, hh] <;> simp only [one_mul, mul_one, ux_xz, xz_uz, uz_xz, xz_ux, ← ux_uz]

private noncomputable def groupEntry (i : Fin 4) : bellGroup :=
  if i = 0 then ⟨1, bellGroup.one_mem⟩
  else if i = 1 then ⟨ux, Or.inr (Or.inl rfl)⟩
  else if i = 2 then ⟨uz, Or.inr (Or.inr (Or.inl rfl))⟩
  else ⟨ux * uz, Or.inr (Or.inr (Or.inr rfl))⟩

private theorem bell_card : Nat.card bellGroup = 4 := by
  have hinj : Function.Injective groupEntry := by
    intro i j h
    have hdiag := congrArg (fun g : bellGroup => g.val.val v01 v01) h
    have hoff := congrArg (fun g : bellGroup => g.val.val v01 v10) h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exfalso
    all_goals
      norm_num [groupEntry, ux, uz, bellX, bellZ, GhzPhase.tensor, GhzPhase.pauliX,
        GhzPhase.pauliZ, Matrix.mul_apply, Matrix.one_apply, sum_basis,
        Fin.prod_univ_two, v00, v01, v10, v11] at hdiag <;>
      norm_num [groupEntry, ux, uz, bellX, bellZ, GhzPhase.tensor, GhzPhase.pauliX,
        GhzPhase.pauliZ, Matrix.mul_apply, Matrix.one_apply, sum_basis,
        Fin.prod_univ_two, v00, v01, v10, v11] at hoff
  have hsurj : Function.Surjective groupEntry := by
    intro g
    have hg : g.val = 1 ∨ g.val = ux ∨ g.val = uz ∨ g.val = ux * uz := g.property
    rcases hg with hg | hg | hg | hg
    · exact ⟨0, Subtype.ext hg.symm⟩
    · exact ⟨1, Subtype.ext hg.symm⟩
    · exact ⟨2, Subtype.ext hg.symm⟩
    · exact ⟨3, Subtype.ext hg.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective groupEntry ⟨hinj, hsurj⟩), Nat.card_fin]

private theorem bell_pauli (g : bellGroup) : g.val.val ∈ GhzPhase.pauliGroup 2 := by
  have hg : g.val = 1 ∨ g.val = ux ∨ g.val = uz ∨ g.val = ux * uz := g.property
  rcases hg with hg | hg | hg | hg
  · rw [hg]
    refine ⟨1, by simp, fun _ => .I, ?_⟩
    change (1 : M) = _
    rw [one_smul]
    ext x y
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      norm_num [GhzPhase.tensor, GhzPhase.pauliMatrix, Matrix.one_apply,
        Fin.prod_univ_two, v00, v01, v10, v11] <;>
      first | decide | rw [if_neg (by decide)]
  · rw [hg]
    exact ⟨1, by simp, fun _ => .X, (one_smul ℂ bellX).symm⟩
  · rw [hg]
    exact ⟨1, by simp, fun _ => .Z, (one_smul ℂ bellZ).symm⟩
  · rw [hg]
    refine ⟨-1, by simp, fun _ => .Y, ?_⟩
    change bellX * bellZ = _
    ext x y
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      norm_num [bellX, bellZ, GhzPhase.tensor, GhzPhase.pauliMatrix, GhzPhase.pauliX,
        GhzPhase.pauliZ, Matrix.mul_apply, sum_basis, Fin.sum_univ_two, Fin.prod_univ_two,
        Matrix.smul_apply, v00, v01, v10, v11, Complex.I_mul_I]

private noncomputable def bellVector : B → ℂ := GhzPhase.vector (n := 2) 0

private theorem v00_const : v00 = fun _ => 0 := by
  funext i
  fin_cases i <;> rfl

private theorem v11_const : v11 = fun _ => 1 := by
  funext i
  fin_cases i <;> rfl

private theorem inv_sqrt2_pos : 0 < (Real.sqrt 2)⁻¹ := by positivity

private theorem bell_values :
    bellVector v00 = (↑(Real.sqrt 2) : ℂ)⁻¹ ∧ bellVector v01 = 0 ∧
    bellVector v10 = 0 ∧ bellVector v11 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
  have h01 : v01 ≠ v00 := by decide
  have h02 : v01 ≠ v11 := by decide
  have h10 : v10 ≠ v00 := by decide
  have h11 : v10 ≠ v11 := by decide
  have hne : v00 ≠ v11 := by decide
  simp [bellVector, GhzPhase.vector, ← v00_const, ← v11_const, h01, h02, h10, h11, hne, hne.symm]

private theorem bell_normalized : (∑ x, ‖bellVector x‖ ^ 2) = 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := bell_values
  rw [sum_basis, h0, h1, h2, h3]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, hsq]
  norm_num

private theorem bellX_preserves : bellX.mulVec bellVector = bellVector := by
  obtain ⟨h0,h1,h2,h3⟩ := bell_values
  simp only [v00, v01, v10, v11] at h0 h1 h2 h3
  funext x
  rcases all_basis x with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, sum_basis, h0, h1, h2, h3, bellX,
      GhzPhase.tensor, GhzPhase.pauliX, Fin.prod_univ_two, v00, v01, v10, v11]

private theorem bellZ_preserves : bellZ.mulVec bellVector = bellVector := by
  obtain ⟨h0,h1,h2,h3⟩ := bell_values
  simp only [v00, v01, v10, v11] at h0 h1 h2 h3
  funext x
  rcases all_basis x with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, sum_basis, h0, h1, h2, h3, bellZ,
      GhzPhase.tensor, GhzPhase.pauliZ, Fin.prod_univ_two, v00, v01, v10, v11]

private theorem bell_space (v : B → ℂ) :
    (∀ g : bellGroup, Matrix.mulVec g.val.val v = v) ↔ ∃ c : ℂ, v = c • bellVector := by
  constructor
  · intro hv
    have hx : bellX.mulVec v = v := hv ⟨ux, Or.inr (Or.inl rfl)⟩
    have hz : bellZ.mulVec v = v := hv ⟨uz, Or.inr (Or.inr (Or.inl rfl))⟩
    have h01 := congrFun hz v01
    have h10 := congrFun hz v10
    have h11 := congrFun hx v11
    simp [Matrix.mulVec, dotProduct, sum_basis, bellZ, GhzPhase.tensor, GhzPhase.pauliZ,
      Fin.prod_univ_two, v00, v01, v10, v11] at h01 h10
    simp [Matrix.mulVec, dotProduct, sum_basis, bellX, GhzPhase.tensor, GhzPhase.pauliX,
      Fin.prod_univ_two, v00, v01, v10, v11] at h11
    change -v v01 = v v01 at h01
    change -v v10 = v v10 at h10
    change v v00 = v v11 at h11
    have h1 : v v01 = 0 := by linear_combination -h01 / 2
    have h2 : v v10 = 0 := by linear_combination -h10 / 2
    have hsqrt : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    refine ⟨v v00 * (↑(Real.sqrt 2) : ℂ), ?_⟩
    funext x
    obtain ⟨h0o,h1o,h2o,h3o⟩ := bell_values
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      simp [Pi.smul_apply, smul_eq_mul, h0o, h1o, h2o, h3o, h1, h2, ← h11,
        mul_assoc, hsqrt]
  · rintro ⟨c, rfl⟩ g
    have hg : g.val = 1 ∨ g.val = ux ∨ g.val = uz ∨ g.val = ux * uz := g.property
    rcases hg with h | h | h | h <;> rw [h]
    · exact Matrix.one_mulVec _
    · change bellX.mulVec (c • bellVector) = _
      rw [Matrix.mulVec_smul, bellX_preserves]
    · change bellZ.mulVec (c • bellVector) = _
      rw [Matrix.mulVec_smul, bellZ_preserves]
    · change (bellX * bellZ).mulVec (c • bellVector) = _
      rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, bellZ_preserves, bellX_preserves]

private theorem bell_stabilizer : GhzPhase.state 2 0 ∈ GhzPhase.stabilizers 2 := by
  exact ⟨bellGroup, bellVector, bell_pauli, by simpa using bell_card, bell_comm,
    bell_normalized, bell_space, rfl⟩

private noncomputable def bellDensity (z : ℂ) : M :=
  Matrix.of fun x y =>
    if x = v00 then
      if y = v00 then 1 / 2 else if y = v11 then star z / 2 else 0
    else if x = v11 then
      if y = v00 then z / 2 else if y = v11 then 1 / 2 else 0
    else 0

private theorem state_eq_density (φ : ℝ) :
    GhzPhase.state 2 φ = bellDensity (Complex.exp (Complex.I * (φ : ℂ))) := by
  let z := Complex.exp (Complex.I * (φ : ℂ))
  have hz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj]
    have hnorm : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
    rw [← Complex.sq_norm, hnorm]
    norm_num
  have hzexp : Complex.exp (Complex.I * (φ : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = 1 := hz
  have hsqrt : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h01 : v01 ≠ v00 := by decide
  have h02 : v01 ≠ v11 := by decide
  have h10 : v10 ≠ v00 := by decide
  have h11 : v10 ≠ v11 := by decide
  have hne : v00 ≠ v11 := by decide
  change GhzPhase.state 2 φ = bellDensity z
  ext x y
  rcases all_basis x with rfl | rfl | rfl | rfl <;>
    rcases all_basis y with rfl | rfl | rfl | rfl <;>
    simp [GhzPhase.state, GhzPhase.vector, bellDensity, Matrix.vecMulVec,
      ← v00_const, ← v11_const, h01, h02, h10, h11, hne, hne.symm, z,
      star_div, Complex.star_def, Complex.conj_ofReal] <;>
    field_simp <;> rw [hsqrt] <;> first
    | rw [hzexp]; norm_num
    | ring

private theorem dist_le_stabilizer (φ : ℝ) :
    GhzPhase.distance (GhzPhase.state 2 φ) ≤
      ∑ a, |GhzPhase.wigner (GhzPhase.state 2 φ) a -
        GhzPhase.wigner (GhzPhase.state 2 0) a| := by
  let x := WithLp.toLp 1 (GhzPhase.wigner (GhzPhase.state 2 φ))
  let y := WithLp.toLp 1 (GhzPhase.wigner (GhzPhase.state 2 0))
  have hy : y ∈ WithLp.toLp 1 '' convexHull ℝ (GhzPhase.wigner '' GhzPhase.stabilizers 2) :=
    ⟨GhzPhase.wigner (GhzPhase.state 2 0),
      subset_convexHull ℝ _ ⟨GhzPhase.state 2 0, bell_stabilizer, rfl⟩, rfl⟩
  have h := Metric.infDist_le_dist_of_mem (x := x) hy
  change GhzPhase.distance (GhzPhase.state 2 φ) ≤ dist x y at h
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)] at h
  simpa [x, y, Real.dist_eq] using h

private def pointOf (x y : B) : GhzPhase.Point 2 := fun i => (x i, y i)

private theorem sum_point {A : Type} [AddCommMonoid A] (f : GhzPhase.Point 2 → A) :
    ∑ a, f a = ∑ x : B, ∑ y : B, f (pointOf x y) := by
  classical
  let e : GhzPhase.Point 2 ≃ B × B :=
    { toFun := fun a => (fun i => (a i).1, fun i => (a i).2)
      invFun := fun p => pointOf p.1 p.2
      left_inv := fun a => funext fun i => Prod.eta (a i)
      right_inv := fun _ => rfl }
  calc
    ∑ a, f a = ∑ p : B × B, f (pointOf p.1 p.2) :=
      Fintype.sum_equiv e f (fun p => f (pointOf p.1 p.2)) (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type (fun p : B × B => f (pointOf p.1 p.2))

private theorem phase_pi_six :
    Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) =
      (↑(Real.sqrt 3 / 2) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  norm_num

private theorem sqrt3_lt_two : Real.sqrt 3 < 2 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private theorem sqrt3_gt_five_thirds : (5 : ℝ) / 3 < Real.sqrt 3 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private theorem wigner_bound :
    (∑ a, |GhzPhase.wigner (GhzPhase.state 2 (Real.pi / 6)) a -
      GhzPhase.wigner (GhzPhase.state 2 0) a|) ≤ 3 / 2 - Real.sqrt 3 / 2 := by
  rw [state_eq_density, state_eq_density, phase_pi_six]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hc : Real.sqrt 3 / 2 < 1 := by linarith [sqrt3_lt_two]
  have wigner_cases (x y : B) :
      |GhzPhase.wigner (bellDensity ((↑(Real.sqrt 3 / 2) : ℂ) +
          (1 / 2 : ℂ) * Complex.I)) (pointOf x y) -
        GhzPhase.wigner (bellDensity 1) (pointOf x y)| =
        if x 0 = x 1 then 1 / 16 else (1 - Real.sqrt 3 / 2) / 8 := by
    have hne : v00 ≠ v11 := by decide
    have h01 : v01 ≠ v00 := by decide
    have h02 : v01 ≠ v11 := by decide
    have h10 : v10 ≠ v00 := by decide
    have h11 : v10 ≠ v11 := by decide
    rcases all_basis x with rfl | rfl | rfl | rfl <;>
      rcases all_basis y with rfl | rfl | rfl | rfl <;>
      simp only [GhzPhase.wigner, GhzPhase.phasePoint, GhzPhase.tensor, GhzPhase.localPoint,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, sum_basis,
        Fin.prod_univ_two, bellDensity, hne, hne.symm, h01, h02, h10, h11,
        if_pos rfl, if_neg] <;>
      norm_num [pointOf, v00, v01, v10, v11, GhzPhase.pauliMatrix, GhzPhase.pauliX, GhzPhase.pauliZ,
        Matrix.one_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        Fin.sum_univ_two, Complex.star_def, map_add, map_div₀, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re, Complex.div_im] <;>
      first
      | rw [abs_of_nonneg (by linarith)] <;> ring
      | rw [abs_of_nonpos (by linarith)] <;> ring
  rw [sum_point]
  simp only [wigner_cases]
  norm_num [sum_basis, v00, v01, v10, v11]
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro target
  have hp := Real.pi_pos
  have h := target 2 (by decide) (Real.pi / 6) (by linarith) (by linarith)
  have hupper := (dist_le_stabilizer (Real.pi / 6)).trans wigner_bound
  simp [GhzPhase.excess, Real.sin_pi_div_six, Real.cos_pi_div_six,
    abs_of_nonneg (Real.sqrt_nonneg 3), abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)] at h
  rw [h] at hupper
  linarith [sqrt3_gt_five_thirds]
