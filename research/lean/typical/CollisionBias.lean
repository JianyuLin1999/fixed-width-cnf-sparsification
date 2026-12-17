import RainbowRate

/-!
# Pairwise independence of monochromatic-edge indicators
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def noise (f : Coloring n k) (Y : Point n) :=
  flag (¬rainbow f Y) - 1/(k:ℝ)

theorem update_off (hv : v ∉ Y) (f : Coloring n k) (x : Fin k) :
    noise (update f v x) Y = noise f Y := by
  have he (w) (hw : w ∈ Y) : update f v x w = f w :=
    update_of_ne (by rintro rfl; exact hv hw) _ _
  have hh : rainbow (update f v x) Y ↔ rainbow f Y := by
    exact ⟨fun h u hu w hw hh => h hu hw ((he u hu).trans (hh.trans (he w hw).symm)),
      fun h u hu w hw hh => h hu hw ((he u hu).symm.trans (hh.trans (he w hw)))⟩
  simp only [noise,hh]

theorem update_on (hk : 0 < k) (hv : v ∈ X) (hx : X.card = 2) (f : Coloring n k) :
    (avg univ fun x => noise (update f v x) X) = 0 := by
  have hr : rainbow f (X.erase v) := by
    obtain ⟨w,he⟩ := card_eq_one.mp (show (X.erase v).card = 1 by
      rw [card_erase_of_mem hv,hx])
    simp [he,rainbow]
  have hs := palette_step hk (notMem_erase v X) f
  rw [insert_erase hv,card_erase_of_mem hv,hx,flag_yes hr,mul_one,line] at hs
  have he : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have hl (x : Fin k) : noise (update f v x) X =
      1-flag (rainbow (update f v x) X) - 1/(k:ℝ) := by
    by_cases h : rainbow (update f v x) X <;> simp [noise,flag,h]
  simp only [hl,avg_sub,hs,avg_const he]
  norm_num

theorem noise_zero (hk : 0 < k) (hx : X.card = 2) :
    (avg univ fun f : Coloring n k => noise f X) = 0 := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < X.card by omega)
  rw [resample_avg hk v _ _ (update_on hk hv hx),avg_const (palette hk)]

theorem noise_cross (hk : 0 < k) (hx : X.card = 2) (hy : Y.card = 2) (hne : X ≠ Y) :
    (avg univ fun f : Coloring n k => noise f X * noise f Y) = 0 := by
  have hs : ¬X ⊆ Y := fun h => hne (eq_of_subset_of_card_le h (by omega))
  obtain ⟨v,hv,hw⟩ := not_subset.mp hs
  rw [resample hk v]
  refine (avg_congr (g:=fun _ => 0) ?_).trans (avg_const (palette hk) 0)
  intro f _
  simp only [update_off hw,mul_comm _ (noise f Y),avg_mul,update_on hk hv hx,mul_zero]

theorem noise_square (hk : 0 < k) (X : Point n) :
    (avg univ fun f : Coloring n k => noise f X * noise f X) ≤ 1 := by
  apply avg_le zero_le_one
  intro f _
  have hp : (0:ℝ) ≤ 1/k := by positivity
  have ht : (1:ℝ)/k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  unfold noise
  have hl := flag_le (¬rainbow f X)
  have hr := flag_nn (¬rainbow f X)
  nlinarith

end
end Typical.Survival
