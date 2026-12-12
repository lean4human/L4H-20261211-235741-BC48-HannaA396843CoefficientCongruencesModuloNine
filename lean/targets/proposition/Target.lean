import Mathlib

def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ,
    PowerSeries.constantCoeff A = 0 →
    PowerSeries.coeff 1 A = 1 →
    A.subst (PowerSeries.X * A - 3 * PowerSeries.X * A ^ 2) = PowerSeries.X ^ 2 →
    ∀ n : ℕ, 3 < n →
      (PowerSeries.coeff n A % 9 = 1 ↔ ∃ k : ℕ, n = 4 ^ k + 1) ∧
        (¬ (∃ k : ℕ, n = 4 ^ k + 1) → 9 ∣ PowerSeries.coeff n A)
