import TollIncrement

/-!
# Separation into exact ranks for both the escape probability and its price
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def part (F : Finset (Point n)) (s : ℕ) := F.filter fun E => E.card = s+1

theorem part_uniform (F : Finset (Point n)) (s : ℕ) : Uniform (part F s) (s+1) :=
  fun _ h => (mem_filter.mp h).2

theorem part_mem {E : Point n} (he : E ∈ F) (h₁ : 0 < E.card) : E ∈ part F (E.card-1) :=
  mem_filter.mpr ⟨he,(Nat.sub_add_cancel h₁).symm⟩

theorem tick_parts (hf : Ranked h F) (i : ℕ) :
    tick F i = ∑ s ∈ range h, tick (part F s) i := by
  have hr (E : Point n) (he : E ∈ F) : E.card-1 ∈ range h := by
    obtain ⟨h₁,h₂⟩ := hf E he
    exact mem_range.mpr (by omega)
  rw [tick,toll,←sum_fiberwise_of_maps_to hr]
  refine sum_congr rfl fun s _ => ?_
  have hh : F.filter (fun E => E.card-1 = s) = part F s := by
    ext E
    simp only [part,mem_filter]
    exact and_congr_right fun he => by have := (hf E he).1;omega
  rw [hh]
  rfl

theorem layers_step (ha : Uniform A j) (hi : i < j) (hf : Ranked h F) :
    law A i (val F) - law A (i+1) (val F) ≤
      ∑ s ∈ range h, observing A F (part F s) h i := by
  unfold observing
  rw [←tip_sum,←tip_before ha hi,←tip_next ha hi,←tip_sub]
  apply tip_mono ha hi
  intro X _ v _
  unfold val
  by_cases hg : Free F X
  · simp only [flag_yes hg,one_mul]
    by_cases hv : Free F (insert v X)
    · rw [flag_yes hv,sub_self]
      exact sum_nonneg fun _ _ => hits_nn _ _ _ _
    rw [flag_no hv,sub_zero]
    unfold Free at hv
    push Not at hv
    obtain ⟨E,he,hs⟩ := hv
    obtain ⟨h₁,h₂⟩ := hf E he
    apply le_trans _ (single_le_sum (f:=fun s => hits (part F s) h X v)
      (fun _ _ => hits_nn _ _ _ _) (mem_range.mpr (show E.card-1 < h by omega)))
    exact hit_of_blocked (fun U hu => hf U (mem_filter.mp hu).1)
      (free_sub (filter_subset _ _) hg) (fun h => h E (part_mem he h₁) hs)
  simp only [flag_no hg,zero_mul,sum_const_zero]
  linarith [flag_nn (Free F (insert v X))]

theorem tick_lower (hn : 0 < n) (hg : Uniform G (s+1)) (hs : s ≤ h)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (i : ℕ) :
    entryRate s n i x y * G.card ≤ x^h * changeAt G i * y := by
  have he := (between_powers (by positivity : 0 ≤ (i:ℝ)/n)
    (show (i:ℝ)/n ≤ ((i:ℝ)+1)/n by gcongr;linarith) s).1
  rw [show ((i:ℝ)+1)/n - (i:ℝ)/n = 1/n by ring] at he
  have hp := factor_pos (s+1)
  have ht := zero_lt_one.trans_le hx
  rw [changeAt,tick,tick,toll_uniform hg,toll_uniform hg,Nat.cast_succ,←mul_sub,←mul_sub]
  calc
    _ = x^s * (G.card*(factor (s+1)*(((s:ℝ)+1)*((i:ℝ)/n)^s*(1/n)))) * y := by
      rw [entryRate,mul_div_assoc x,mul_pow]
      ring
    _ ≤ _ := by gcongr

end
end Typical.Survival
