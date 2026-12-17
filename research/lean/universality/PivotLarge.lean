import PivotRepeat

/-!
# The linear-size case on a single available set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem mark_order {A B : Prop} (h : A → B) : mark A ≤ mark B := by
  by_cases ha : A
  · simp [h ha,ha]
  simpa [ha] using mark_nonneg B

theorem fills_mono (h : Fills G A d Δ ρ m) (hs : A ⊆ B) : Fills G B d Δ ρ m := by
  intro J hj hd ho
  obtain ⟨F,hf,h'⟩ := h J hj hd ho
  exact ⟨F,hf,h'.trans hs⟩

theorem loss_anti (G : Host n) (d Δ : ℕ) (ρ : ℝ) (m : ℕ) :
    Antitone (lossAt G d Δ ρ m) := by
  rw [loss_eq]
  exact misses_anti ..

theorem one_test (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < m)
    (ha : available G d W) (hw : W.card = m) (Δ : ℕ) (ρ : ℝ) :
    coin (pairs n) p (lossAt G d Δ ρ m) ≤ universalError m Δ ρ p := by
  obtain ⟨f,hf⟩ := space_exists hw hx
  have hi : Set.InjOn f W := (mem_filter.mp hf).2
  obtain ⟨e,he,_,_,h⟩ := inverse_on hw hi
  have hs : (pairs m).image (Finset.image e) ⊆ pairs n := by
    intro E hE
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hE
    exact mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_image_of_injective _ he,(mem_powersetCard.mp hu).2]⟩
  refine (coin_more hp hp' (loss_anti G d Δ ρ m) hs).trans ?_
  rw [coin_push (image_injective he)]
  refine coin_mono hp hp' (fun R _ => mark_order (mt (fun hu => ?_)))
  exact lift_universal hu ha hw hi h

theorem large_loss (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < m)
    (ha : available G d W) (hw : W.card = m)
    (hf : universalError m Δ ρ p ≤ 1/2) (hq : j * p ≤ q) (hu : q ≤ 1) :
    coin (pairs n) q (lossAt G d Δ ρ m) ≤ room j := by
  refine amplify (loss_anti ..) ?_ hp hp' ((one_test hp hp' hx ha hw _ _).trans hf) hq hu
  intro X
  unfold lossAt mark
  split <;> simp

end
end Flagship.Containers.Routing.Universality.Pivot
