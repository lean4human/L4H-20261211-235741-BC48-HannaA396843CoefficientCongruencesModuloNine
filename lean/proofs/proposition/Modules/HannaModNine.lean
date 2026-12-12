import D5.S1.Recurrence.Invariants.HannaPrimeSubstitutionIntegrality

/-
Adapted from TruReTuring's parity proof for OEIS A396843, licensed under Apache-2.0.
https://github.com/the-omega-institute/trureturing/blob/5019e7e5695ef13d81ffb7db68657ad7f7da11a9/D5/S1/Recurrence/Parity/CompositionalSquareAllOddCoefficients.lean

The Apache 2.0 license is reproduced in docs/licenses/trureturing-Apache-2.0.txt.
The adaptation uses the integer substitution x(A − 3A²) and constructs a full
series by lifting its degree-five polynomial approximation.
-/

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (Agree)

namespace HannaModNine

variable {R : Type*} [CommRing R]

private theorem agree_iff (d : ℕ) (f g : PowerSeries R) :
    Agree d f g ↔ (X : PowerSeries R) ^ d ∣ f - g := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem agree_X {d : ℕ} {f g : PowerSeries R}
    (h : Agree d f g) : Agree (d + 1) (X * f) (X * g) := by
  intro n hn
  cases n with
  | zero => simp
  | succ n => simpa using h n (by omega)

private noncomputable def inner (f : PowerSeries R) : PowerSeries R :=
  X * (f - C (3 : R) * f ^ 2)

private theorem inner_zero (f : PowerSeries R) : constantCoeff (inner f) = 0 := by
  simp [inner]

private theorem inner_order {f : PowerSeries R} (hf : constantCoeff f = 0) :
    (X : PowerSeries R) ^ 2 ∣ inner f := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hf
  refine ⟨u - C (3 : R) * X * u ^ 2, ?_⟩
  dsimp [inner]
  ring

private theorem square_agree {d : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : Agree d f g) : Agree (d + 1) (f ^ 2) (g ^ 2) := by
  apply (agree_iff _ _ _).mpr
  have hd := (agree_iff _ _ _).mp h
  have hz : X ∣ f + g := X_dvd_iff.mpr (by simp [hf, hg])
  have hm := mul_dvd_mul hd hz
  rw [← pow_succ] at hm
  convert hm using 1
  ring

private theorem inner_agree {d : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : Agree d f g) : Agree (d + 1) (inner f) (inner g) := by
  apply agree_X
  intro n hn
  simp only [map_sub, coeff_C_mul, h n hn,
    square_agree hf hg h n (by omega)]

private theorem inner_top {d : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : Agree d f g) :
    coeff (d + 1) (inner f) - coeff (d + 1) (inner g) =
      coeff d f - coeff d g := by
  simp only [inner, coeff_succ_X_mul, map_sub, coeff_C_mul]
  rw [square_agree hf hg h d (by omega)]
  ring

private theorem pow_agree_extra {d k : ℕ} {u v : PowerSeries R}
    (hu : X ^ 2 ∣ u) (hv : X ^ 2 ∣ v) (h : Agree d u v) (hk : 2 ≤ k) :
    Agree (d + 2) (u ^ k) (v ^ k) := by
  apply (agree_iff _ _ _).mpr
  have hd := (agree_iff _ _ _).mp h
  have hu' : X ^ 2 ∣ u ^ (k - 1) :=
    hu.trans (dvd_pow_self u (by omega))
  have hp : X ^ d ∣ u ^ (k - 1) - v ^ (k - 1) :=
    hd.trans (sub_dvd_pow_sub_pow u v (k - 1))
  have hfirst := mul_dvd_mul hd hu'
  have hsecond := mul_dvd_mul hv hp
  have hfirst' : X ^ (d + 2) ∣ (u - v) * u ^ (k - 1) := by
    simpa only [pow_add] using hfirst
  have hsecond' : X ^ (d + 2) ∣ v * (u ^ (k - 1) - v ^ (k - 1)) := by
    rw [show d + 2 = 2 + d by omega, pow_add]
    exact hsecond
  have huk : u ^ k = u * u ^ (k - 1) := by
    calc
      u ^ k = u ^ (1 + (k - 1)) := by congr 1; omega
      _ = u * u ^ (k - 1) := by rw [pow_add, pow_one]
  have hvk : v ^ k = v * v ^ (k - 1) := by
    calc
      v ^ k = v ^ (1 + (k - 1)) := by congr 1; omega
      _ = v * v ^ (k - 1) := by rw [pow_add, pow_one]
  convert dvd_add hfirst' hsecond' using 1
  rw [huk, hvk]
  ring

private theorem subst_inner_top {d : ℕ} {f u v : PowerSeries R}
    (hf1 : coeff 1 f = 1) (hu : X ^ 2 ∣ u) (hv : X ^ 2 ∣ v)
    (h : Agree d u v) :
    coeff d (f.subst u) - coeff d (f.subst v) = coeff d u - coeff d v := by
  have hu0 : constantCoeff u = 0 :=
    X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans hu)
  have hv0 : constantCoeff v = 0 :=
    X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans hv)
  rw [coeff_subst' (.of_constantCoeff_zero hu0),
    coeff_subst' (.of_constantCoeff_zero hv0),
    ← finsum_sub_distrib
      (coeff_subst_finite' (.of_constantCoeff_zero hu0) f d)
      (coeff_subst_finite' (.of_constantCoeff_zero hv0) f d)]
  rw [finsum_eq_single _ 1]
  · simp [hf1]
  · intro k hk
    obtain (_ | _ | k) := k
    · simp
    · exact (hk rfl).elim
    · rw [pow_agree_extra hu hv h (by omega) d (by omega)]
      simp

private theorem subst_outer_agree {d : ℕ} {f g u : PowerSeries R}
    (h : Agree d f g) (hu : X ^ 2 ∣ u) :
    Agree (2 * d) (f.subst u) (g.subst u) := by
  have hu0 : constantCoeff u = 0 :=
    X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans hu)
  intro n hn
  rw [coeff_subst' (.of_constantCoeff_zero hu0),
    coeff_subst' (.of_constantCoeff_zero hu0)]
  apply finsum_congr
  intro k
  by_cases hk : k < d
  · rw [h k hk]
  · have hz : coeff n (u ^ k) = 0 := by
      apply X_pow_dvd_iff.mp (show X ^ (2 * k) ∣ u ^ k by
        simpa only [pow_mul] using pow_dvd_pow_of_dvd hu k)
      omega
    rw [hz, smul_zero, smul_zero]

private theorem composition_top {d : ℕ} {f g : PowerSeries R}
    (hd : 2 ≤ d) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (h : Agree d f g) :
    coeff (d + 1) (f.subst (inner f)) - coeff (d + 1) (g.subst (inner g)) =
      coeff d f - coeff d g := by
  have hi := subst_inner_top hf1 (inner_order hf) (inner_order hg)
    (inner_agree hf hg h)
  have ho := subst_outer_agree h (inner_order hg) (d + 1) (by omega)
  have ht := inner_top hf hg h
  linear_combination hi + ho + ht

noncomputable def residual (f : PowerSeries ℤ) : PowerSeries ℤ :=
  f.subst (inner f) - X ^ 2

noncomputable def seed : PowerSeries ℤ :=
  X + C 3 * X ^ 2 + C 15 * X ^ 3 + C 117 * X ^ 4 + C 975 * X ^ 5

theorem seed_zero : constantCoeff seed = 0 := by simp [seed]

theorem seed_one : coeff 1 seed = 1 := by simp [seed, coeff_X_pow]

theorem seed_five : coeff 5 seed = 975 := by simp [seed, coeff_X, coeff_X_pow]

private theorem normalized {f : PowerSeries ℤ} (h : Agree 6 f seed) :
    constantCoeff f = 0 ∧ coeff 1 f = 1 := by
  constructor
  · simpa only [coeff_zero_eq_constantCoeff, seed_zero] using h 0 (by decide)
  · simpa only [seed_one] using h 1 (by decide)

private theorem residual_top (n : ℕ) (hn : 6 ≤ n) (f g : PowerSeries ℤ)
    (hf : Agree 6 f seed) (hg : Agree 6 g seed) (h : Agree n f g) :
    coeff (n + 1) (residual f) - coeff (n + 1) (residual g) = 1 * (coeff n f - coeff n g) := by
  simpa only [residual, map_sub, one_mul, sub_sub_sub_cancel_right] using
    composition_top (by omega : 2 ≤ n) (normalized hf).1 (normalized hg).1 (normalized hf).2 h

private theorem residual_agree (n : ℕ) (hn : 6 ≤ n) (f g : PowerSeries ℤ)
    (hf : Agree 6 f seed) (hg : Agree 6 g seed) (h : Agree n f g) :
    Agree (n + 1) (residual f) (residual g) := by
  have hi := inner_agree (normalized hf).1 (normalized hg).1 h
  have hu := inner_order (normalized hf).1
  have hu0 : constantCoeff (inner f) = 0 := inner_zero f
  have hv0 : constantCoeff (inner g) = 0 := inner_zero g
  intro k hk
  simp only [residual, map_sub]
  congr 1
  rw [subst_outer_agree h hu k (by omega)]
  exact D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.agree_subst hu0 hv0
    (fun _ _ => rfl) hi k hk

private theorem residual_seed : Agree (6 + 1) (residual seed) 0 := by
  let a := inner seed
  have hs : HasSubst a := .of_constantCoeff_zero (inner_zero seed)
  have hsubst : seed.subst a = a + C 3 * a ^ 2 + C 15 * a ^ 3 + C 117 * a ^ 4 + C 975 * a ^ 5 := by
    rw [← coe_substAlgHom hs]
    simp only [seed, map_add, map_mul, map_pow, substAlgHom_X, map_ofNat]
  have q : residual seed = a + C 3 * a ^ 2 + C 15 * a ^ 3 + C 117 * a ^ 4 + C 975 * a ^ 5 - X ^ 2 := by
    rw [residual, hsubst]
  intro n hn
  rw [q]
  dsimp [a, inner, seed]
  simp only [map_ofNat]
  ring_nf
  interval_cases n <;>
    norm_num [coeff_X_pow, coeff_X, coeff_ofNat_mul]

theorem exists_series :
    ∃ f : PowerSeries ℤ, constantCoeff f = 0 ∧ coeff 1 f = 1 ∧
      f.subst (X * f - 3 * X * f ^ 2) = X ^ 2 ∧ coeff 5 f = 975 := by
  obtain ⟨f, ha, he⟩ :=
    D5.S1.Recurrence.Invariants.HannaPrimeSubstitutionIntegrality.General.Lifting.exists_lifted
      residual seed 6 1 1 (fun x => -x) residual_agree residual_top (by simp) residual_seed
  have hm : inner f = X * f - 3 * X * f ^ 2 := by
    simp only [inner, map_ofNat]
    ring
  refine ⟨f, (normalized ha).1, (normalized ha).2, ?_, (ha 5 (by decide)).trans seed_five⟩
  rw [← hm]
  exact sub_eq_zero.mp he

end HannaModNine
