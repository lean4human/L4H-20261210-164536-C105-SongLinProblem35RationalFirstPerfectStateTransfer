import Mathlib
import Target

private def a3MatZ : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]

private def m1MatZ : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    if i.val % 3 = j.val % 3 then
      a3MatZ ⟨i.val / 3, by omega⟩ ⟨j.val / 3, by omega⟩
    else 0

private def m2MatZ : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    if i.val / 3 = j.val / 3 then
      a3MatZ ⟨i.val % 3, by omega⟩ ⟨j.val % 3, by omega⟩
    else 0

private def r2MatZ : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, -1, 0, 0, 0, 0, -1, -1],
    ![0, -1, -1, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, -1, 1],
    ![0, -1, 1, 0, 0, 0, 0, 1, -1]]

private def aZMatZ : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![ 0,  0,  0, -1,  0,  0,  1,  1,  1],
    ![ 0,  0, -1,  0,  0,  0,  0,  1,  0],
    ![ 0,  1,  0,  0,  1,  1,  0,  0,  1],
    ![ 1,  0,  0,  0, -1,  1, -1,  0,  0],
    ![ 0,  0, -1,  1,  0, -1,  0,  0, -1],
    ![ 0,  0, -1, -1,  1,  0,  0,  0,  1],
    ![-1,  0,  0,  1,  0,  0,  0,  1, -1],
    ![-1, -1,  0,  0,  0,  0, -1,  0, -1],
    ![-1,  0, -1,  0,  1, -1,  1,  1,  0]]

private noncomputable def liftZ (M : Matrix (Fin 9) (Fin 9) ℤ) : Matrix (Fin 9) (Fin 9) ℂ :=
  (Int.castRingHom ℂ).mapMatrix M

private noncomputable def m1Mat : Matrix (Fin 9) (Fin 9) ℂ := liftZ m1MatZ
private noncomputable def m2Mat : Matrix (Fin 9) (Fin 9) ℂ := liftZ m2MatZ
private noncomputable def rMat : Matrix (Fin 9) (Fin 9) ℂ := (1 / 2 : ℂ) • liftZ r2MatZ
private noncomputable def aZMat : Matrix (Fin 9) (Fin 9) ℂ := liftZ aZMatZ

private noncomputable def hZMat : Matrix (Fin 9) (Fin 9) ℂ :=
  Complex.I • aZMat

private lemma r2Z_mul_self : r2MatZ * r2MatZ = (4 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
private lemma m1Z_comm_m2Z : m1MatZ * m2MatZ = m2MatZ * m1MatZ := by decide
private lemma m1Z_cube : m1MatZ * (m1MatZ * m1MatZ) = (-3 : ℤ) • m1MatZ := by decide
private lemma m2Z_cube : m2MatZ * (m2MatZ * m2MatZ) = (-3 : ℤ) • m2MatZ := by decide
private lemma aZZ_eq_conj : (4 : ℤ) • aZMatZ = r2MatZ * (m1MatZ + m2MatZ) * r2MatZ := by decide
private lemma aZZ_skew : ∀ i j : Fin 9, aZMatZ j i = -aZMatZ i j := by decide
private lemma aZZ_diag : ∀ i : Fin 9, aZMatZ i i = 0 := by decide
private lemma aZZ_entries : ∀ i j : Fin 9,
    aZMatZ i j = 0 ∨ aZMatZ i j = 1 ∨ aZMatZ i j = -1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [aZMatZ]

private lemma liftZ_mul (A B : Matrix (Fin 9) (Fin 9) ℤ) :
    liftZ (A * B) = liftZ A * liftZ B := map_mul _ A B

private lemma liftZ_add (A B : Matrix (Fin 9) (Fin 9) ℤ) :
    liftZ (A + B) = liftZ A + liftZ B := map_add _ A B

private lemma liftZ_one : liftZ (1 : Matrix (Fin 9) (Fin 9) ℤ) = 1 := map_one _

private lemma liftZ_smul (k : ℤ) (M : Matrix (Fin 9) (Fin 9) ℤ) :
    liftZ (k • M) = (k : ℂ) • liftZ M := by
  ext i j
  simp only [liftZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    Int.coe_castRingHom, smul_eq_mul, Int.cast_mul]

private lemma rMat_mul_self : rMat * rMat = 1 := by
  rw [rMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← liftZ_mul, r2Z_mul_self,
    liftZ_smul, liftZ_one, smul_smul]
  norm_num

private lemma m1_comm_m2 : m1Mat * m2Mat = m2Mat * m1Mat := by
  rw [m1Mat, m2Mat, ← liftZ_mul, ← liftZ_mul, m1Z_comm_m2Z]

private lemma m1_cube : m1Mat * (m1Mat * m1Mat) = (-3 : ℂ) • m1Mat := by
  rw [m1Mat, ← liftZ_mul, ← liftZ_mul, m1Z_cube, liftZ_smul]
  norm_num

private lemma m2_cube : m2Mat * (m2Mat * m2Mat) = (-3 : ℂ) • m2Mat := by
  rw [m2Mat, ← liftZ_mul, ← liftZ_mul, m2Z_cube, liftZ_smul]
  norm_num

private lemma aZ_eq_conj : aZMat = rMat * (m1Mat + m2Mat) * rMat := by
  rw [aZMat, rMat, m1Mat, m2Mat, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← liftZ_add, ← liftZ_mul, ← liftZ_mul, ← aZZ_eq_conj, liftZ_smul, smul_smul]
  norm_num

private lemma hZ_isMixed : SongLin35.IsMixedAdjacency hZMat := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [hZMat, aZMat, liftZ, Matrix.conjTranspose_apply, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_I, map_intCast]
    rw [aZZ_skew i j]
    push_cast
    ring
  · intro a
    simp only [hZMat, aZMat, liftZ, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul, aZZ_diag a, Int.cast_zero, mul_zero]
  · intro a b
    simp only [hZMat, aZMat, liftZ, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul]
    rcases aZZ_entries a b with h | h | h <;> rw [h] <;> simp

private noncomputable def expFormula (M : Matrix (Fin 9) (Fin 9) ℂ) (t : ℝ) :
    Matrix (Fin 9) (Fin 9) ℂ :=
  1 + ((Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 : ℝ) : ℂ) • M +
    (((1 - Real.cos (Real.sqrt 3 * t)) / 3 : ℝ) : ℂ) • (M * M)

private lemma hasDerivAt_expFormula (M : Matrix (Fin 9) (Fin 9) ℂ)
    (hM : M * (M * M) = (-3 : ℂ) • M) (t : ℝ) :
    letI : MetricSpace (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpMetricSpace
    letI : NormedAddCommGroup (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAddCommGroup
    letI : NormedRing (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedRing
    letI : NormedSpace ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedSpace
    letI : NormedAlgebra ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAlgebra
    letI : NormedSpace ℝ (Matrix (Fin 9) (Fin 9) ℂ) := NormedSpace.restrictScalars ℝ ℂ _
    HasDerivAt (fun s : ℝ => expFormula M s) (M * expFormula M t) t := by
  let : MetricSpace (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpMetricSpace
  let : NormedAddCommGroup (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAddCommGroup
  let : NormedRing (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedRing
  let : NormedSpace ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedSpace
  let : NormedAlgebra ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAlgebra
  let : NormedSpace ℝ (Matrix (Fin 9) (Fin 9) ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (Real.sqrt 3 * s) / Real.sqrt 3)
      (Real.cos (Real.sqrt 3 * t)) t := by
    have ha : HasDerivAt (fun s : ℝ => Real.sin (Real.sqrt 3 * s))
        (Real.cos (Real.sqrt 3 * t) * (Real.sqrt 3 * 1)) t :=
      (Real.hasDerivAt_sin (Real.sqrt 3 * t)).comp t ((hasDerivAt_id t).const_mul (Real.sqrt 3))
    have hb := ha.div_const (Real.sqrt 3)
    have heq : Real.cos (Real.sqrt 3 * t) * (Real.sqrt 3 * 1) / Real.sqrt 3 =
        Real.cos (Real.sqrt 3 * t) := by
      field_simp [hs3]
    rwa [heq] at hb
  have h2 : HasDerivAt (fun s : ℝ => (1 - Real.cos (Real.sqrt 3 * s)) / 3)
      (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) t := by
    have ha : HasDerivAt (fun s : ℝ => 1 - Real.cos (Real.sqrt 3 * s))
        (-(-Real.sin (Real.sqrt 3 * t) * (Real.sqrt 3 * 1))) t :=
      ((Real.hasDerivAt_cos (Real.sqrt 3 * t)).comp t
        ((hasDerivAt_id t).const_mul (Real.sqrt 3))).const_sub 1
    have hb := ha.div_const 3
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have heq : -(-Real.sin (Real.sqrt 3 * t) * (Real.sqrt 3 * 1)) / 3 =
        Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 := by
      field_simp [hs3]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rwa [heq] at hb
  have h1c : HasDerivAt (fun s : ℝ => ((Real.sin (Real.sqrt 3 * s) / Real.sqrt 3 : ℝ) : ℂ))
      ((Real.cos (Real.sqrt 3 * t) : ℝ) : ℂ) t := h1.ofReal_comp
  have h2c : HasDerivAt (fun s : ℝ => (((1 - Real.cos (Real.sqrt 3 * s)) / 3 : ℝ) : ℂ))
      ((Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 : ℝ) : ℂ) t := h2.ofReal_comp
  have hd : HasDerivAt (fun s : ℝ => expFormula M s)
      (0 + ((Real.cos (Real.sqrt 3 * t) : ℝ) : ℂ) • M +
        ((Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 : ℝ) : ℂ) • (M * M)) t := by
    unfold expFormula
    exact ((hasDerivAt_const t (1 : Matrix (Fin 9) (Fin 9) ℂ)).add (h1c.smul_const M)).add
      (h2c.smul_const (M * M))
  convert hd using 1
  simp only [expFormula, mul_add, mul_one, Matrix.mul_smul, hM, smul_smul, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma exp_eq_expFormula (M : Matrix (Fin 9) (Fin 9) ℂ)
    (hM : M * (M * M) = (-3 : ℂ) • M) (t : ℝ) :
    letI : MetricSpace (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpMetricSpace
    letI : NormedAddCommGroup (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAddCommGroup
    letI : NormedRing (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedRing
    letI : NormedSpace ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedSpace
    letI : NormedAlgebra ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAlgebra
    NormedSpace.exp ((t : ℂ) • M) = expFormula M t := by
  let : MetricSpace (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpMetricSpace
  let : NormedAddCommGroup (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAddCommGroup
  let : NormedRing (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedRing
  let : NormedSpace ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedSpace
  let : NormedAlgebra ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAlgebra
  let : NormedSpace ℝ (Matrix (Fin 9) (Fin 9) ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  let : NormedAlgebra ℝ (Matrix (Fin 9) (Fin 9) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let : NormedAlgebra ℚ (Matrix (Fin 9) (Fin 9) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hsmulR : ∀ (r : ℝ) (N : Matrix (Fin 9) (Fin 9) ℂ), (r : ℂ) • N = r • N := fun r N => rfl
  let g : ℝ → Matrix (Fin 9) (Fin 9) ℂ := fun s =>
    NormedSpace.exp (s • (-M)) * expFormula M s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h_exp : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-M)))
        (NormedSpace.exp (s • (-M)) * (-M)) s :=
      hasDerivAt_exp_smul_const (-M) s
    have h_prod := h_exp.mul (hasDerivAt_expFormula M hM s)
    convert h_prod using 1
    simp [mul_assoc]
  have hg_const : g t = g 0 := by
    have hdiff : ∀ s : ℝ, DifferentiableAt ℝ g s := fun s => (hg_deriv s).differentiableAt
    have hzero : ∀ s : ℝ, deriv g s = 0 := fun s => (hg_deriv s).deriv
    exact is_const_of_deriv_eq_zero hdiff hzero t 0
  have hg0 : g 0 = 1 := by
    simp [g, expFormula, NormedSpace.exp_zero]
  rw [hg0] at hg_const
  have hcancel : NormedSpace.exp ((t : ℂ) • M) * NormedSpace.exp (t • (-M)) = 1 := by
    rw [hsmulR]
    have hc : Commute (t • M) (t • (-M)) := by
      simp [Commute, SemiconjBy]
    rw [← NormedSpace.exp_add_of_commute hc]
    have h0 : t • M + t • (-M) = 0 := by simp
    rw [h0, NormedSpace.exp_zero]
  calc NormedSpace.exp ((t : ℂ) • M)
      = NormedSpace.exp ((t : ℂ) • M) * 1 := (mul_one _).symm
    _ = NormedSpace.exp ((t : ℂ) • M) * (NormedSpace.exp (t • (-M)) * expFormula M t) := by
          rw [← hg_const]
    _ = (NormedSpace.exp ((t : ℂ) • M) * NormedSpace.exp (t • (-M))) * expFormula M t := by
          rw [mul_assoc]
    _ = expFormula M t := by rw [hcancel, one_mul]

private lemma evolution_hZ_eq (t : ℝ) :
    SongLin35.evolution hZMat t = rMat * (expFormula m1Mat t * expFormula m2Mat t) * rMat := by
  let : MetricSpace (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpMetricSpace
  let : NormedAddCommGroup (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAddCommGroup
  let : NormedRing (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedRing
  let : NormedSpace ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedSpace
  let : NormedAlgebra ℂ (Matrix (Fin 9) (Fin 9) ℂ) := Matrix.instL2OpNormedAlgebra
  let : NormedAlgebra ℚ (Matrix (Fin 9) (Fin 9) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold SongLin35.evolution hZMat
  have hsmul : (-Complex.I * (t : ℂ)) • (Complex.I • aZMat) = (t : ℂ) • aZMat := by
    rw [smul_smul]
    congr 1
    ring_nf
    simp [Complex.I_sq]
  rw [hsmul, aZ_eq_conj]
  let uR : (Matrix (Fin 9) (Fin 9) ℂ)ˣ := ⟨rMat, rMat, rMat_mul_self, rMat_mul_self⟩
  have hconj : (t : ℂ) • (rMat * (m1Mat + m2Mat) * rMat) =
      (uR : Matrix (Fin 9) (Fin 9) ℂ) * ((t : ℂ) • (m1Mat + m2Mat)) * (↑uR⁻¹ : Matrix (Fin 9) (Fin 9) ℂ) := by
    simp only [uR, Units.val_mk, Units.inv_mk, Matrix.smul_mul, Matrix.mul_smul]
  rw [hconj, NormedSpace.exp_units_conj]
  simp only [uR, Units.val_mk, Units.inv_mk]
  rw [smul_add]
  have hcomm : Commute ((t : ℂ) • m1Mat) ((t : ℂ) • m2Mat) := by
    simp [Commute, SemiconjBy, m1_comm_m2]
  rw [NormedSpace.exp_add_of_commute hcomm, exp_eq_expFormula m1Mat m1_cube t,
      exp_eq_expFormula m2Mat m2_cube t]

private def b00Z : Matrix (Fin 9) (Fin 9) ℤ := r2MatZ * r2MatZ
private def b10Z : Matrix (Fin 9) (Fin 9) ℤ := r2MatZ * (m1MatZ + m2MatZ) * r2MatZ
private def b20Z : Matrix (Fin 9) (Fin 9) ℤ := r2MatZ * (m1MatZ * m1MatZ + m2MatZ * m2MatZ) * r2MatZ
private def b11Z : Matrix (Fin 9) (Fin 9) ℤ := r2MatZ * (m1MatZ * m2MatZ) * r2MatZ
private def b21Z : Matrix (Fin 9) (Fin 9) ℤ :=
  r2MatZ * (m1MatZ * m1MatZ * m2MatZ + m1MatZ * (m2MatZ * m2MatZ)) * r2MatZ
private def b22Z : Matrix (Fin 9) (Fin 9) ℤ :=
  r2MatZ * ((m1MatZ * m1MatZ) * (m2MatZ * m2MatZ)) * r2MatZ

private lemma conj_liftZ (M : Matrix (Fin 9) (Fin 9) ℤ) :
    rMat * liftZ M * rMat = (1 / 4 : ℂ) • liftZ (r2MatZ * M * r2MatZ) := by
  rw [rMat, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← liftZ_mul, ← liftZ_mul]
  norm_num

private lemma matrix_poly_expand (R A B : Matrix (Fin 9) (Fin 9) ℂ) (a b : ℂ) :
    R * ((1 + a • A + b • (A * A)) * (1 + a • B + b • (B * B))) * R =
      R * R + a • (R * (A + B) * R) + b • (R * (A * A + B * B) * R) +
      (a * a) • (R * (A * B) * R) + (a * b) • (R * (A * A * B + A * (B * B)) * R) +
      (b * b) • (R * ((A * A) * (B * B)) * R) := by
  simp only [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_smul, mul_assoc]
  rw [mul_comm b a]
  abel

private lemma evolution_entry_eq (t : ℝ) (i j : Fin 9) :
    let α : ℝ := Real.sin (Real.sqrt 3 * t) / Real.sqrt 3
    let β : ℝ := (1 - Real.cos (Real.sqrt 3 * t)) / 3
    SongLin35.evolution hZMat t i j =
      ((((b00Z i j : ℝ) + (b10Z i j : ℝ) * α + (b20Z i j : ℝ) * β +
        (b11Z i j : ℝ) * α ^ 2 + (b21Z i j : ℝ) * (α * β) +
        (b22Z i j : ℝ) * β ^ 2) / 4 : ℝ) : ℂ) := by
  intro α β
  rw [evolution_hZ_eq]
  have hexp :
      rMat * (expFormula m1Mat t * expFormula m2Mat t) * rMat =
        (1 / 4 : ℂ) • (liftZ b00Z + (α : ℂ) • liftZ b10Z + (β : ℂ) • liftZ b20Z +
          ((α : ℂ) * (α : ℂ)) • liftZ b11Z + ((α : ℂ) * (β : ℂ)) • liftZ b21Z +
          ((β : ℂ) * (β : ℂ)) • liftZ b22Z) := by
    have h00 : rMat * rMat = (1 / 4 : ℂ) • liftZ b00Z := by
      have h := conj_liftZ (1 : Matrix (Fin 9) (Fin 9) ℤ)
      rw [liftZ_one, mul_one] at h
      simpa [b00Z] using h
    have h10 : rMat * (m1Mat + m2Mat) * rMat = (1 / 4 : ℂ) • liftZ b10Z := by
      rw [m1Mat, m2Mat, ← liftZ_add, conj_liftZ]; rfl
    have h20 : rMat * (m1Mat * m1Mat + m2Mat * m2Mat) * rMat = (1 / 4 : ℂ) • liftZ b20Z := by
      rw [m1Mat, m2Mat, ← liftZ_mul, ← liftZ_mul, ← liftZ_add, conj_liftZ]; rfl
    have h11 : rMat * (m1Mat * m2Mat) * rMat = (1 / 4 : ℂ) • liftZ b11Z := by
      rw [m1Mat, m2Mat, ← liftZ_mul, conj_liftZ]; rfl
    have h21 : rMat * (m1Mat * m1Mat * m2Mat + m1Mat * (m2Mat * m2Mat)) * rMat =
        (1 / 4 : ℂ) • liftZ b21Z := by
      rw [m1Mat, m2Mat, ← liftZ_mul, ← liftZ_mul, ← liftZ_mul, ← liftZ_mul, ← liftZ_add, conj_liftZ]; rfl
    have h22 : rMat * ((m1Mat * m1Mat) * (m2Mat * m2Mat)) * rMat = (1 / 4 : ℂ) • liftZ b22Z := by
      rw [m1Mat, m2Mat, ← liftZ_mul, ← liftZ_mul, ← liftZ_mul, conj_liftZ]; rfl
    rw [smul_add, smul_add, smul_add, smul_add, smul_add,
      smul_comm (1 / 4 : ℂ) (α : ℂ), smul_comm (1 / 4 : ℂ) (β : ℂ),
      smul_comm (1 / 4 : ℂ) ((α : ℂ) * (α : ℂ)), smul_comm (1 / 4 : ℂ) ((α : ℂ) * (β : ℂ)),
      smul_comm (1 / 4 : ℂ) ((β : ℂ) * (β : ℂ))]
    rw [← h00, ← h10, ← h20, ← h11, ← h21, ← h22]
    exact matrix_poly_expand rMat m1Mat m2Mat (α : ℂ) (β : ℂ)
  rw [hexp]
  simp only [Matrix.add_apply, Matrix.smul_apply, liftZ, RingHom.mapMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul]
  push_cast
  ring

private noncomputable def uVal (t : ℝ) : ℝ :=
  (1 + 2 * Real.cos (Real.sqrt 3 * t)) / 3

private noncomputable def vVal (t : ℝ) : ℝ :=
  (1 - Real.cos (Real.sqrt 3 * t) + Real.sqrt 3 * Real.sin (Real.sqrt 3 * t)) / 3

private noncomputable def wVal (t : ℝ) : ℝ :=
  (1 - Real.cos (Real.sqrt 3 * t) - Real.sqrt 3 * Real.sin (Real.sqrt 3 * t)) / 3

private lemma uvw_sq_sum (t : ℝ) : uVal t ^ 2 + vVal t ^ 2 + wVal t ^ 2 = 1 := by
  unfold uVal vVal wVal
  have hcs := Real.sin_sq_add_cos_sq (Real.sqrt 3 * t)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hcs, hs3]

private lemma evol_entry_real_check (t : ℝ) (i j : Fin 9) (r : ℝ)
    (h : ((b00Z i j : ℝ) + (b10Z i j : ℝ) * (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) +
      (b20Z i j : ℝ) * ((1 - Real.cos (Real.sqrt 3 * t)) / 3) +
      (b11Z i j : ℝ) * (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) ^ 2 +
      (b21Z i j : ℝ) * ((Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) * ((1 - Real.cos (Real.sqrt 3 * t)) / 3)) +
      (b22Z i j : ℝ) * ((1 - Real.cos (Real.sqrt 3 * t)) / 3) ^ 2) / 4 = r) :
    SongLin35.evolution hZMat t i j = (r : ℂ) := by
  rw [evolution_entry_eq, h]

private lemma b_col0_0 :
    b00Z 0 0 = 4 ∧ b10Z 0 0 = 0 ∧ b20Z 0 0 = -16 ∧ b11Z 0 0 = 0 ∧ b21Z 0 0 = 0 ∧ b22Z 0 0 = 16 := by decide
private lemma b_col0_1 :
    b00Z 1 0 = 0 ∧ b10Z 1 0 = 0 ∧ b20Z 1 0 = -4 ∧ b11Z 1 0 = 0 ∧ b21Z 1 0 = 4 ∧ b22Z 1 0 = 4 := by decide
private lemma b_col0_2 :
    b00Z 2 0 = 0 ∧ b10Z 2 0 = 0 ∧ b20Z 2 0 = -4 ∧ b11Z 2 0 = 0 ∧ b21Z 2 0 = -4 ∧ b22Z 2 0 = 12 := by decide
private lemma b_col0_3 :
    b00Z 3 0 = 0 ∧ b10Z 3 0 = 4 ∧ b20Z 3 0 = 4 ∧ b11Z 3 0 = 0 ∧ b21Z 3 0 = -8 ∧ b22Z 3 0 = -8 := by decide
private lemma b_col0_4 :
    b00Z 4 0 = 0 ∧ b10Z 4 0 = 0 ∧ b20Z 4 0 = 0 ∧ b11Z 4 0 = 4 ∧ b21Z 4 0 = 8 ∧ b22Z 4 0 = 4 := by decide
private lemma b_col0_5 :
    b00Z 5 0 = 0 ∧ b10Z 5 0 = 0 ∧ b20Z 5 0 = 0 ∧ b11Z 5 0 = -4 ∧ b21Z 5 0 = 0 ∧ b22Z 5 0 = 4 := by decide
private lemma b_col0_6 :
    b00Z 6 0 = 0 ∧ b10Z 6 0 = -4 ∧ b20Z 6 0 = 4 ∧ b11Z 6 0 = 0 ∧ b21Z 6 0 = 8 ∧ b22Z 6 0 = -8 := by decide
private lemma b_col0_7 :
    b00Z 7 0 = 0 ∧ b10Z 7 0 = -4 ∧ b20Z 7 0 = 0 ∧ b11Z 7 0 = 4 ∧ b21Z 7 0 = 4 ∧ b22Z 7 0 = 0 := by decide
private lemma b_col0_8 :
    b00Z 8 0 = 0 ∧ b10Z 8 0 = -4 ∧ b20Z 8 0 = 0 ∧ b11Z 8 0 = -4 ∧ b21Z 8 0 = 12 ∧ b22Z 8 0 = 0 := by decide
private lemma b_entry_04 :
    b00Z 0 4 = 0 ∧ b10Z 0 4 = 0 ∧ b20Z 0 4 = 0 ∧ b11Z 0 4 = 4 ∧ b21Z 0 4 = -8 ∧ b22Z 0 4 = 4 := by decide

private lemma evol_col0 (t : ℝ) :
    SongLin35.evolution hZMat t 0 0 = ((uVal t ^ 2 : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 1 0 = ((-(uVal t * vVal t + uVal t * wVal t + wVal t * vVal t + wVal t ^ 2) / 2 : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 2 0 = ((-(uVal t * vVal t + uVal t * wVal t - wVal t * vVal t - wVal t ^ 2) / 2 : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 3 0 = ((vVal t * uVal t : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 4 0 = ((vVal t ^ 2 : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 5 0 = ((vVal t * wVal t : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 6 0 = ((wVal t * uVal t : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 7 0 = ((-(uVal t * vVal t - uVal t * wVal t + wVal t * vVal t - wVal t ^ 2) / 2 : ℝ) : ℂ) ∧
    SongLin35.evolution hZMat t 8 0 = ((-(uVal t * vVal t - uVal t * wVal t - wVal t * vVal t + wVal t ^ 2) / 2 : ℝ) : ℂ) := by
  have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  have hsq4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_0
    rw [h00, h10, h20, h11, h21, h22]; unfold uVal; push_cast; field_simp [hs3]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_1
    rw [h00, h10, h20, h11, h21, h22]; unfold uVal vVal wVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_2
    rw [h00, h10, h20, h11, h21, h22]; unfold uVal vVal wVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_3
    rw [h00, h10, h20, h11, h21, h22]; unfold uVal vVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_4
    rw [h00, h10, h20, h11, h21, h22]; unfold vVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_5
    rw [h00, h10, h20, h11, h21, h22]; unfold vVal wVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_6
    rw [h00, h10, h20, h11, h21, h22]; unfold uVal wVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_7
    rw [h00, h10, h20, h11, h21, h22]; unfold uVal vVal wVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring
  · apply evol_entry_real_check
    obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_col0_8
    rw [h00, h10, h20, h11, h21, h22]; unfold uVal vVal wVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring

private lemma evol_04 (t : ℝ) :
    SongLin35.evolution hZMat t 0 4 = ((wVal t ^ 2 : ℝ) : ℂ) := by
  have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  have hsq4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  apply evol_entry_real_check
  obtain ⟨h00, h10, h20, h11, h21, h22⟩ := b_entry_04
  rw [h00, h10, h20, h11, h21, h22]; unfold wVal; push_cast; field_simp [hs3]; ring_nf; simp only [hsq, hsq3, hsq4]; ring

private lemma pst_0_target (c : Fin 9) (t : ℝ) (h : SongLin35.PST hZMat 0 c t) :
    c = 0 ∨ c = 4 := by
  unfold SongLin35.PST at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := evol_col0 t
  have hsum := uvw_sq_sum t
  set u := uVal t
  set v := vVal t
  set w := wVal t
  have hnorm : ∀ r : ℝ, ‖(r : ℂ)‖ = 1 → r ^ 2 = 1 := by
    intro r hr
    rw [Complex.norm_real, Real.norm_eq_abs] at hr
    nlinarith [sq_abs r]
  let r1 : ℝ := -(u * v + u * w + w * v + w ^ 2) / 2
  let r2 : ℝ := -(u * v + u * w - w * v - w ^ 2) / 2
  let r7 : ℝ := -(u * v - u * w + w * v - w ^ 2) / 2
  let r8 : ℝ := -(u * v - u * w - w * v + w ^ 2) / 2
  have hid : u ^ 4 + v ^ 4 + (u * v) ^ 2 + (u * w) ^ 2 + (v * w) ^ 2 +
      (r1 ^ 2 + r2 ^ 2 + r7 ^ 2 + r8 ^ 2) = (u ^ 2 + v ^ 2 + w ^ 2) ^ 2 := by
    dsimp [r1, r2, r7, r8]; ring
  have hsum2 : (u ^ 2 + v ^ 2 + w ^ 2) ^ 2 = 1 := by rw [hsum]; norm_num
  have hid1 : u ^ 4 + v ^ 4 + (u * v) ^ 2 + (u * w) ^ 2 + (v * w) ^ 2 +
      r1 ^ 2 + r2 ^ 2 + r7 ^ 2 + r8 ^ 2 = 1 := by linarith
  match c with
  | 0 => exact Or.inl rfl
  | 1 =>
    rw [h1] at h
    have hr : r1 ^ 2 = 1 := hnorm _ h
    have hu4 : u ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r2 ^ 2 := sq_nonneg _
      have : 0 ≤ r7 ^ 2 := sq_nonneg _
      have : 0 ≤ r8 ^ 2 := sq_nonneg _
      linarith
    have hv4 : v ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r2 ^ 2 := sq_nonneg _
      have : 0 ≤ r7 ^ 2 := sq_nonneg _
      have : 0 ≤ r8 ^ 2 := sq_nonneg _
      linarith
    have hu : u = 0 := eq_zero_of_pow_eq_zero hu4
    have hv : v = 0 := eq_zero_of_pow_eq_zero hv4
    dsimp [r1] at hr
    rw [hu, hv] at hr hsum
    nlinarith
  | 2 =>
    rw [h2] at h
    have hr : r2 ^ 2 = 1 := hnorm _ h
    have hu4 : u ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r1 ^ 2 := sq_nonneg _
      have : 0 ≤ r7 ^ 2 := sq_nonneg _
      have : 0 ≤ r8 ^ 2 := sq_nonneg _
      linarith
    have hv4 : v ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r1 ^ 2 := sq_nonneg _
      have : 0 ≤ r7 ^ 2 := sq_nonneg _
      have : 0 ≤ r8 ^ 2 := sq_nonneg _
      linarith
    have hu : u = 0 := eq_zero_of_pow_eq_zero hu4
    have hv : v = 0 := eq_zero_of_pow_eq_zero hv4
    dsimp [r2] at hr
    rw [hu, hv] at hr hsum
    nlinarith
  | 3 =>
    rw [h3] at h
    have hr := hnorm _ h
    nlinarith [sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg w]
  | 4 => exact Or.inr rfl
  | 5 =>
    rw [h5] at h
    have hr := hnorm _ h
    nlinarith [sq_nonneg (v ^ 2 - w ^ 2), sq_nonneg u]
  | 6 =>
    rw [h6] at h
    have hr := hnorm _ h
    nlinarith [sq_nonneg (w ^ 2 - u ^ 2), sq_nonneg v]
  | 7 =>
    rw [h7] at h
    have hr : r7 ^ 2 = 1 := hnorm _ h
    have hu4 : u ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r1 ^ 2 := sq_nonneg _
      have : 0 ≤ r2 ^ 2 := sq_nonneg _
      have : 0 ≤ r8 ^ 2 := sq_nonneg _
      linarith
    have hv4 : v ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r1 ^ 2 := sq_nonneg _
      have : 0 ≤ r2 ^ 2 := sq_nonneg _
      have : 0 ≤ r8 ^ 2 := sq_nonneg _
      linarith
    have hu : u = 0 := eq_zero_of_pow_eq_zero hu4
    have hv : v = 0 := eq_zero_of_pow_eq_zero hv4
    dsimp [r7] at hr
    rw [hu, hv] at hr hsum
    nlinarith
  | 8 =>
    rw [h8] at h
    have hr : r8 ^ 2 = 1 := hnorm _ h
    have hu4 : u ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r1 ^ 2 := sq_nonneg _
      have : 0 ≤ r2 ^ 2 := sq_nonneg _
      have : 0 ≤ r7 ^ 2 := sq_nonneg _
      linarith
    have hv4 : v ^ 4 = 0 := by
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ (u * v) ^ 2 := sq_nonneg _
      have : 0 ≤ (u * w) ^ 2 := sq_nonneg _
      have : 0 ≤ (v * w) ^ 2 := sq_nonneg _
      have : 0 ≤ r1 ^ 2 := sq_nonneg _
      have : 0 ≤ r2 ^ 2 := sq_nonneg _
      have : 0 ≤ r7 ^ 2 := sq_nonneg _
      linarith
    have hu : u = 0 := eq_zero_of_pow_eq_zero hu4
    have hv : v = 0 := eq_zero_of_pow_eq_zero hv4
    dsimp [r8] at hr
    rw [hu, hv] at hr hsum
    nlinarith

private lemma first_return_0 :
    SongLin35.IsFirstPositiveTransfer hZMat 0 0 (2 * Real.pi / Real.sqrt 3) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · unfold SongLin35.PST
    rw [(evol_col0 _).1, Complex.norm_real, Real.norm_eq_abs]
    unfold uVal
    have hmul : Real.sqrt 3 * (2 * Real.pi / Real.sqrt 3) = 2 * Real.pi := by
      field_simp [hs3.ne']
    rw [hmul, Real.cos_two_pi]
    norm_num
  · intro s hs0 hslt hst
    unfold SongLin35.PST at hst
    rw [(evol_col0 s).1, Complex.norm_real, Real.norm_eq_abs] at hst
    unfold uVal at hst
    have hcos_ge : -1 ≤ Real.cos (Real.sqrt 3 * s) := Real.neg_one_le_cos _
    have hcos_eq : Real.cos (Real.sqrt 3 * s) = 1 := by
      have hsq : ((1 + 2 * Real.cos (Real.sqrt 3 * s)) / 3) ^ 2 = 1 := by
        rw [abs_of_nonneg (sq_nonneg _)] at hst
        exact hst
      nlinarith
    have hlt : Real.sqrt 3 * s < 2 * Real.pi := by
      have := mul_lt_mul_of_pos_left hslt hs3
      rwa [mul_div_cancel₀ _ hs3.ne'] at this
    have hpos : 0 < Real.sqrt 3 * s := mul_pos hs3 hs0
    have hcos_lt : Real.cos (Real.sqrt 3 * s) < 1 := by
      by_cases hpi : Real.sqrt 3 * s ≤ Real.pi
      · have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hpi⟩ hpos
        simpa using h1
      · push Not at hpi
        have h2 : 0 < 2 * Real.pi - Real.sqrt 3 * s := by linarith
        have h3 : 2 * Real.pi - Real.sqrt 3 * s ≤ Real.pi := by linarith
        have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h2.le, h3⟩ h2
        rw [Real.cos_two_pi_sub, Real.cos_zero] at h1
        exact h1
    linarith

private lemma first_transfer_0_4 :
    SongLin35.IsFirstPositiveTransfer hZMat 0 4 (2 * Real.pi / (3 * Real.sqrt 3)) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · unfold SongLin35.PST
    rw [(evol_col0 _).2.2.2.2.1, Complex.norm_real, Real.norm_eq_abs]
    unfold vVal
    have hmul : Real.sqrt 3 * (2 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
      field_simp [hs3.ne']
    rw [hmul]
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hcos, hsin]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hv : (1 - -(1 / 2 : ℝ) + Real.sqrt 3 * (Real.sqrt 3 / 2)) / 3 = 1 := by nlinarith [hsq3]
    rw [hv]
    norm_num
  · intro s hs0 hslt hst
    unfold SongLin35.PST at hst
    rw [(evol_col0 s).2.2.2.2.1, Complex.norm_real, Real.norm_eq_abs] at hst
    have hsum := uvw_sq_sum s
    have hv1 : vVal s ^ 2 = 1 := by
      rw [abs_of_nonneg (sq_nonneg _)] at hst
      exact hst
    have hu0 : uVal s = 0 := by nlinarith [sq_nonneg (uVal s), sq_nonneg (wVal s)]
    unfold uVal at hu0
    have hcos_eq : Real.cos (Real.sqrt 3 * s) = -(1 / 2 : ℝ) := by linarith
    have hlt : Real.sqrt 3 * s < 2 * Real.pi / 3 := by
      have := mul_lt_mul_of_pos_left hslt hs3
      have heq : Real.sqrt 3 * (2 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
        field_simp [hs3.ne']
      rwa [heq] at this
    have hpos : 0 < Real.sqrt 3 * s := mul_pos hs3 hs0
    have hcos_gt : -(1 / 2 : ℝ) < Real.cos (Real.sqrt 3 * s) := by
      have h2pi3 : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
      have h1 := Real.strictAntiOn_cos ⟨hpos.le, by linarith⟩ ⟨by positivity, h2pi3⟩ hlt
      have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      linarith
    linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrev := hprop 9 hZMat hZ_isMixed 0 4
    (2 * Real.pi / Real.sqrt 3) (2 * Real.pi / (3 * Real.sqrt 3))
    (by decide)
    first_return_0
    first_transfer_0_4
    (fun c ⟨t, ht⟩ => pst_0_target c t ht)
    ⟨(1 / 3 : ℚ), by
      push_cast
      field_simp [hs3.ne', Real.pi_pos.ne']⟩
  unfold SongLin35.PST at hrev
  rw [evol_04, Complex.norm_real, Real.norm_eq_abs] at hrev
  unfold wVal at hrev
  have hmul : Real.sqrt 3 * (2 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
    field_simp [hs3.ne']
  rw [hmul] at hrev
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin] at hrev
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hw : (1 - -(1 / 2 : ℝ) - Real.sqrt 3 * (Real.sqrt 3 / 2)) / 3 = 0 := by nlinarith [hsq3]
  rw [hw] at hrev
  norm_num at hrev
