import RepairCuts

/-!
# The cost of replacing a subgraph by one complete bipartite block
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

def skew (a b : ℝ) := a*|1-b|+b*|1-a|

theorem skew_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ skew a b :=
  add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))

theorem skew_symm (a b : ℝ) : skew a b = skew b a := add_comm _ _

theorem paired_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ c) (hd : b ≤ d) :
    2*a*b+skew a b ≤ 2*c*d+skew c d := by
  have aux {x y : ℝ} (h : x ≤ y) : x+|1-x| ≤ y+|1-y| := by
    rcases le_total x 1 with hx|hx
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      linarith [le_abs_self (1-y)]
    rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (by linarith : 1-y ≤ 0)]
    linarith
  have h₁ := mul_le_mul hc (aux hd) (by positivity) (ha.trans hc)
  have h₂ := mul_le_mul hd (aux hc) (by positivity) (hb.trans hd)
  unfold skew
  linarith

def offer (H : Graph V) (w : V → ℝ) (A B : Finset V) :=
  links H w A A + links H w B B + 2*(vol w A * vol w B - links H w A B) +
    skew (vol w A) (vol w B)

theorem offer_nn (hw : ∀ i, 0 < w i) (H : Graph V) (A B : Finset V) :
    0 ≤ offer H w A B := by
  unfold offer
  exact add_nonneg (add_nonneg (add_nonneg (links_nn hw _ _ _) (links_nn hw _ _ _))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (links_cap hw _ _ _))))
    (skew_nn (vol_nn hw A) (vol_nn hw B))

theorem offer_mono (hw : ∀ i, 0 < w i) (H : Graph V)
    (hd : Disjoint A B) (hu : U ⊆ A) (hv : X ⊆ B) :
    offer H w U X + links H w (U ∪ X) (U ∪ X) ≤
    offer H w A B + links H w (A ∪ B) (A ∪ B) := by
  rw [links_union (hd.mono hu hv),links_union hd]
  unfold offer
  linarith only [paired_mono (vol_nn hw U) (vol_nn hw X) (vol_mono hw hu) (vol_mono hw hv),
    links_mono hw H hu hu,links_mono hw H hv hv]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
