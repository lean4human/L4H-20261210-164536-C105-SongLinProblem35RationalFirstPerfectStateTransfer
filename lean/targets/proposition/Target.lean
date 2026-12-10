import Mathlib

open scoped Matrix.Norms.L2Operator

/-- Hermitian adjacency of a finite simple unweighted mixed graph. -/
def SongLin35.IsMixedAdjacency {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  H.IsHermitian ∧
    (∀ a, H a a = 0) ∧
    ∀ a b, H a b = 0 ∨ H a b = 1 ∨ H a b = Complex.I ∨ H a b = -Complex.I

/-- The transition matrix for the adjacency walk. -/
noncomputable def SongLin35.evolution {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- The coordinate in row b and column a has unit modulus exactly at PST from a to b. -/
def SongLin35.PST {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) (t : ℝ) : Prop :=
  ‖SongLin35.evolution H t b a‖ = 1

/-- The first positive transfer time from a to b. For b = a this is the minimum
vertex period, with any unit phase allowed. -/
def SongLin35.IsFirstPositiveTransfer {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) (t : ℝ) : Prop :=
  0 < t ∧ SongLin35.PST H a b t ∧
    ∀ s : ℝ, 0 < s → s < t → ¬ SongLin35.PST H a b s

/-- The affirmative assertion of Song–Lin Problem 35 for a two-vertex transfer class.
Song, arXiv:2610.08333v1, Theorem 7.3, gives a counterexample. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ), SongLin35.IsMixedAdjacency H →
    ∀ (a b : Fin n) (T τ : ℝ), a ≠ b →
      SongLin35.IsFirstPositiveTransfer H a a T →
      SongLin35.IsFirstPositiveTransfer H a b τ →
      (∀ c : Fin n, (∃ t : ℝ, SongLin35.PST H a c t) → c = a ∨ c = b) →
      (∃ q : ℚ, (q : ℝ) = τ / T) →
      SongLin35.PST H b a τ
