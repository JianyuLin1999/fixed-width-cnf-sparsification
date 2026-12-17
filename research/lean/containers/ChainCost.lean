import ChainOverlaps

/-!
# A root with disjoint descendant branches
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def Pays (H : Graph V) (W : Finset V) (q a b : ℝ) : Prop :=
  ∃ G, Covers G H ∧ b * bill q G ≤ loss (odds a) H W

theorem covers_joint (ha : Covers A H) (hb : Covers B G) : Covers (A ∪ B) (H ∪ G) := by
  constructor
  · intro E he
    rcases mem_union.mp he with h|h
    · obtain ⟨F,hf,hs⟩ := ha.1 E h
      exact ⟨F,mem_union_left _ hf,hs⟩
    · obtain ⟨F,hf,hs⟩ := hb.1 E h
      exact ⟨F,mem_union_right _ hf,hs⟩
  · intro F hf
    rcases mem_union.mp hf with h|h
    · obtain ⟨hn,E,he,hs⟩ := ha.2 F h
      exact ⟨hn,E,mem_union_left _ he,hs⟩
    · obtain ⟨hn,E,he,hs⟩ := hb.2 F h
      exact ⟨hn,E,mem_union_right _ he,hs⟩

theorem Pays.join (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hd : Disjoint W U) (hH : Based H W) (hA : Based A U)
    (h : Pays H W q a b) (h' : Pays A U q a b) :
    Pays (H ∪ A) (W ∪ U) q a b := by
  obtain ⟨F,hf,h₁⟩ := h
  obtain ⟨G,hg,h₂⟩ := h'
  refine ⟨_,covers_joint hf hg,?_⟩
  rw [loss_add hH hd hA (odds_nonneg ha)]
  have hx : bill q (F ∪ G) ≤ bill q F + bill q G := subadd (fun _ => hq) _ _
  refine (mul_le_mul_of_nonneg_left hx hb).trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₂

theorem chance_min (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ x)
    (hH : Based H W) (hy : b*x ≤ loss (odds a) H W) :
    chance b * min 1 x ≤ hit W a H := by
  let y := min 1 x
  have h₀ : 0 ≤ y := le_min zero_le_one hz
  have h₁ : y ≤ 1 := min_le_left _ _
  have h₂ : b*y ≤ loss (odds a) H W :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb).trans hy
  obtain ⟨hp,he⟩ := log_okay (fun E hx => (hH E hx).1) ha W
  have hc := convexOn_exp.2 (Set.mem_univ (-b)) (Set.mem_univ 0)
    h₀ (sub_nonneg.mpr h₁) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hc
  have h₃ : Real.log (law W a (okay H)) ≤ y * (-b) := by linarith
  have h₄ := (Real.exp_le_exp.mpr h₃).trans hc
  rw [Real.exp_log hp] at h₄
  change chance b * y ≤ 1 - law W a (okay H)
  unfold chance
  linarith

theorem hit_loss (ha : 0 ≤ a) (hH : Based H W) :
    hit W a H ≤ loss (odds a) H W := by
  obtain ⟨hp,he⟩ := log_okay (fun E hx => (hH E hx).1) ha W
  unfold hit
  linarith [Real.log_le_sub_one_of_pos hp]

end Shadow

end
end Flagship.Containers.Routing
