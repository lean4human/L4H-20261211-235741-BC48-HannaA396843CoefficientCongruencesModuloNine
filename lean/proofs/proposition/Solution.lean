-- trureturing-ref: 5019e7e5695ef13d81ffb7db68657ad7f7da11a9
import Target
import HannaModNine

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  obtain ⟨A, hzero, hone, hequation, hfifth⟩ := HannaModNine.exists_series
  have hf := (conjecture A hzero hone hequation 5 (by decide)).1.mpr ⟨1, by decide⟩
  rw [hfifth] at hf
  norm_num at hf
