import RatioGate

/-!
# A fixed denominator for the whole sequence of exposures
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem split (hp : 0 < p) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : Based H W) :
    score H W (a+t) p ∅ ≤ law W a (score H W t p) := by
  obtain ⟨K,hk,he⟩ := attained H W ∅ (a+t) (p/4)
  have hu : 0 ≤ p/4 := by positivity
  have hl := att_legal (by positivity) hu hb.empty_ok he
  change value H W (a+t) (p/4) ∅ ≤ _
  rw [←he,ratio,div_le_iff₀ (Z_pos hu hl W),mul_comm _ (Sprinkle.Z K W (p/4) ∅),
    ←law_scale,start,←law_union]
  refine law_mono ha fun Y hy => ?_
  have he' := section_bound hu ht hk hy
  rw [empty_union,mul_comm] at he'
  exact he'

theorem aggregate (hp : 0 < p) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : Based H W) :
    0 < law W a (score H W t p) ∧
    law W a (fun X => score H W t p X * debt H W t p X) ≤
      debt H W (a+t) p ∅ * law W a (score H W t p) := by
  let f := score H W t p
  let y := law W a f
  let d := debt H W (a+t) p ∅
  have hz : 0 < score H W (a+t) p ∅ :=
    val_pos (by positivity) (by positivity) hb.empty_ok W
  have hc := split hp ht ha hb
  have hy : 0 < y := hz.trans_le hc
  refine ⟨hy,le_trans (b := law W a (fun X => d * f X + 1*(y-f X))) ?_ ?_⟩
  · exact law_mono ha fun X _ => by
      have h := tangent (by decide : 0 < 1) hy hz (by rw [pow_one];exact hc)
        (show 0 ≤ score H W t p X from val_nn ht (by positivity) _ _ _)
      rw [pow_one,Nat.cast_one] at h
      exact h
  rw [law_plus W a (1:ℝ) (fun X => d * f X) (fun X => y-f X),
    law_scale,law_sub' (fun _ => y) f,law_const]
  exact le_of_eq (by change d*y + 1*(y-y) = d*y; ring)

theorem transfer (hp : 0 < p) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hb : Based H W) (hc : 0 ≤ c+b) {f : Finset V → ℝ}
    (hu : ∀ X, Legal H X → x ≤ f X + b * debt H W t p X)
    (hv : law W a (fun X => score H W t p X * f X) ≤
      c * law W a (fun X => score H W t p X * debt H W t p X)) :
    x ≤ (c+b) * debt H W (a+t) p ∅ := by
  let g := score H W t p
  let d := fun X => g X * debt H W t p X
  have hv' : law W a (fun X => x * g X) ≤ law W a (fun X => g X * f X + b * d X) := by
    apply law_mono ha
    intro X _
    by_cases hx : Legal H X
    · have hh := mul_le_mul_of_nonneg_right (hu X hx)
        (show 0 ≤ score H W t p X from val_nn ht (by positivity) _ _ _)
      exact hh.trans_eq (by unfold d g; ring)
    simp [d,g,score,val_zero hx]
  rw [law_scale,law_plus W a b (fun X => g X * f X) d] at hv'
  obtain ⟨hp',he⟩ := aggregate hp ht ha hb
  apply le_of_mul_le_mul_right _ hp'
  calc
    _ ≤ c * law W a d + b * law W a d := hv'.trans (add_le_add hv le_rfl)
    _ = (c+b) * law W a d := (add_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hc).trans_eq (by ring)

end
end Flagship.Containers.Routing.RatioBound
