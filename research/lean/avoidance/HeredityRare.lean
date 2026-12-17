import HeredityRatio
import ReachRare

/-!
# The conditional mass of all minimal suppressed sets
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a s δ b u c z M R : ℝ} {m k n r i h j d : ℕ}


theorem minimal_rank (H : Graph V) (W X : Finset V) (t c : ℝ) (k : ℕ) :
    ranked (trim (rare H W X t c k)) W k :=
  fun _ hf => rare_rank H W X t c k _ (mem_filter.mp hf).1

theorem total (ht : 0 ≤ t) (hx : Legal H X)
    (hc : 0 < c) (hc' : c ≤ 1/8) (hM : 1 ≤ M)
    (hd : D H W t X - k*Real.log c ≤ M)
    (hR : 32*k*M ≤ R) (hl : R*c ≤ 1/2) :
    loadSum (trim (rare H W X t c k)) H W t X ≤
      2*(R*c)*D H W t X*Z H W t X := by
  have hr := minimal_rank H W X t c k
  have hm : 0 < M := by linarith
  have hr' : 0 ≤ R := le_trans (by positivity) hR
  have hz := Z_pos ht hx W
  let L := trim (rare H W X t c k)
  rw [loadSum,bySize (A:=L) (fun F hf => ⟨(hr F hf).1,(hr F hf).2.2⟩)]
  refine le_trans (b:=∑ i ∈ range k,(R*c)^(i+1)*D H W t X*Z H W t X) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have h₀ := (links (i:=i+1) ht hx hc hc' hd).relative ht hx hM (by omega)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi)) (by norm_num)) hm.le).trans hR)
    have hu : ∀ E ∈ L.filter (fun E => E.card = i+1),
        Z H W t (X ∪ E) ≤ c^(i+1) * Z H W t X := by
      intro E he
      obtain ⟨he,he'⟩ := mem_filter.mp he
      rw [←he']
      exact (mem_filter.mp (mem_filter.mp he).1).2.2.2.2.le
    exact (level_load ht (fun E he => (mem_filter.mp he).2) hu).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
        (show 0 ≤ c^(i+1) by positivity)) hz.le).trans_eq (by rw [mul_pow,pow_succ R i];ring))
  rw [←sum_mul,←sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Reach.geom (by positivity) hl _) (D_nn ht hx W)) hz.le

theorem trim_ok (A : Graph V) (Y : Finset V) :
    Legal (trim A) Y ↔ Legal A Y := by
  constructor
  · intro h E he hs
    obtain ⟨F,hf,hu⟩ := trim_cover _ _ he
    exact h F hf (hu.trans hs)
  · exact fun h E he => h E (mem_filter.mp he).1

theorem trim_eq (A : Graph V) (W : Finset V) (a : ℝ) :
    D (trim A) W a ∅ = D A W a ∅ := by
  simp only [D,Z,okay,trim_ok]

end
end Flagship.Containers.Routing.Sprinkle.Heredity
