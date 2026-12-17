import FiberRecall

/-!
# A uniform input family with sharp first-order dictionary cost
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

open Typical
variable [Fintype I] [Nonempty I] [Fintype V] [Fintype W] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {r u c : ℕ} {P : Side (Finset V) A} {Q : Side (Finset W) B}
  {s : A → Finset V} {q : B → Finset W} {w ρ : ℝ}

/-- The family precedes the dictionary in the quantifier order. -/
structure Family (k : ℕ) (F : Finset (Graph n k)) (t w K ρ : ℝ) : Prop where
  occurs : ∀ H ∈ F, Occurs H
  upper : (F.card:ℝ) ≤ Real.exp (K*(1+Real.log t))
  lower : ∀ D : Dictionary n, (2:ℝ)^n*D.card ≤ Real.exp ((1-20*ρ)*K*Real.log t) →
    ∃ H ∈ F, ∀ W ∈ D, Inaccurate (cut ρ t w) (accuracy ρ t w) (solutions (edges n k) H) W

theorem wired (I : Type) [Fintype I] [Nonempty I]
    (hk : 0 < k) (hr : r+u = k)
    (hp : P.Block w (blockRate w)) (hq : Q.Block w (blockRate w))
    (hw : Wires k r P s) (hz : Wires k u Q q)
    (hn : Fintype.card (Joint I V W) + k ≤ n) :
    ∃ F, ∀ (ρ : ℝ) (c : ℕ), Regime ρ (size I) w (size A) (size B) c →
      Family (n:=n) k F (size I) w (size I*size A*size B) ρ := by
  let m := n-Fintype.card (Joint I V W)
  have hm : k ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    unfold m
    omega
  have hc : Fintype.card (Fin n) = Fintype.card (Joint I V W ⊕ Fin m) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    unfold m
    omega
  let f := Fintype.equivOfCardEq hc
  let e := divide I V W
  let input (G : Matrix (I × A) (I × B)) := graph k f (filled (Fin m) k (actual P Q G))
  refine ⟨(menus I A B).image input,?_⟩
  intro ρ c h
  constructor
  · intro H hH
    obtain ⟨G,_,rfl⟩ := mem_image.mp hH
    exact graph_occurs (fill_appears (actual_appears hw hz G) hk hm) f
  · exact (Nat.cast_le.mpr card_image_le).trans (menus_count _ _ _)
  intro D hd
  have hd' : ((fixed k f e D).card:ℝ) ≤ Real.exp (capacity ρ (size I) (size A) (size B)) := by
    refine le_trans ?_ hd
    exact_mod_cast fixed_card k f e D
  obtain ⟨G,hG,hg⟩ := leading h hp hq (fixed k f e D) hd'
  refine ⟨input G,mem_image_of_mem _ (menus_iff.mpr hG),?_⟩
  exact fiber_recall (assignment f e (pairs (P.product I) (Q.product I) G)
    (actual_uniform hw hz hr G)) (Real.exp_pos _).le hg

end
end Robust.Cube
