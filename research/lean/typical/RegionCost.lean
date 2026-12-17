import TwoRounds

/-!
# The two-fraction obstruction for arbitrary lists of regions
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n s : ℕ} {x y z q u w d γ ε : ℝ}

def need (x y : ℝ) := 1-(x+y)/2

structure Feasible (γ d x y : ℝ) : Prop where
  lower : 1/4 ≤ d
  fraction : 0 < x
  order : x ≤ y
  last : y ≤ 1
  strict : d < cap γ*x^2
  triple : 16*d < 9*x^2
  pair : y = 1 ∨ 16*d < 4*y^2+3*x^2

def Obstruction (s : ℕ) (γ d x y u : ℝ) (n : ℕ) (H : Graph n 2) :=
  ∀ I, Listed H I s (sizeAt 2 γ n) u d (leak γ n) → need x y * n ≤ (I.card:ℝ)

theorem slack (h : Feasible γ d x y) :
    ∃ ε : ℝ, 0 < ε ∧ d < x^2-ε ∧ d < bill (x^2-ε) (x^2+ε) 3 ∧
      (y = 1 ∨ (d < bill (y^2-ε) (y^2+ε) 2 ∧
        d < (y^2-ε)/4+((x^2-ε)/4-(x^2+ε)/16))) := by
  have hd := h.lower
  have ht := h.triple
  have hy := pow_le_pow_left₀ h.fraction.le h.order 2
  rcases h.pair with he | hp
  · obtain ⟨ε,he',he''⟩ := exists_between (show 0 < (9*x^2-16*d)/15 by linarith)
    refine ⟨ε,he',by linarith,?_,Or.inl he⟩
    norm_num [bill,Nat.choose_two_right]
    linarith
  obtain ⟨ε,he,hε⟩ := exists_between (lt_min (show 0 < (9*x^2-16*d)/15 by linarith)
    (show 0 < (4*y^2+3*x^2-16*d)/9 by linarith))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hε
  refine ⟨ε,he,by linarith,?_,Or.inr ⟨?_,by linarith⟩⟩ <;>
    norm_num [bill,Nat.choose_two_right] <;> linarith

theorem obstruction (hg : 1 < γ) (hg' : γ < 2) (h : Feasible γ d x y) :
    ∃ w : ℝ, 0 < w ∧ ∀ u, u ≤ w → ∀ s, WHP 2 (Obstruction s γ d x y u) := by
  obtain ⟨ε,he,hd,ht,hp⟩ := slack h
  have hy := pow_le_pow_left₀ h.fraction.le h.order 2
  have hy' := h.strict.trans_le (mul_le_mul_of_nonneg_left hy (cap_pos _).le)
  obtain ⟨a,ha,hA⟩ := steps hg hg' h.fraction (h.order.trans h.last) h.lower h.strict
    hd (sub_lt_self _ he) (lt_add_of_pos_right _ he)
  obtain ⟨b,hb,hB⟩ := steps (z:=y^2-ε) hg hg' (h.fraction.trans_le h.order)
    h.last h.lower hy' (by linarith) (sub_lt_self _ he) (lt_add_of_pos_right _ he)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro u hu s
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu
  apply ((hA u hu₁ s).and (hB u hu₂ s)).mono
  filter_upwards [eventually_ge_atTop 2] with n hn H hH I hI
  have hs : Small I d := fun R hr => (hI.small R hr).2
  exact two_rounds (y:=y) (u:=y^2-ε) (w:=y^2+ε) hn hs ht (hH.1 I hI)
    (hp.imp_right fun hh => ⟨hh.1,hh.2,hH.2 I hI⟩)

end
end Typical.FirstWindow
