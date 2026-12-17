import ExplicitHost
import PositiveRuleScale
import Resistance

/-!
# Uniform all-scale obstruction from a prescribed positive formula
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube

open Robust.Scale Filter
variable {β δ s C α : ℝ} {t n M : ℕ}


open Typical Flagship.Projected

def expense (k n : ℕ) (s b : ℝ) := b * Flagship.Grouping.cost n k (level n s)

structure HardHost (H : Graph n k) (s b τ π : ℝ) : Prop where
  occurs : Occurs H
  rates : 0 < π ∧ π ≤ τ ∧ 2*Real.exp s*τ ≤ (n:ℝ)⁻¹
  lower : ∀ W, cheap W (expense k n s b) →
    Inaccurate τ π (Typical.solutions (edges n k) H) W

theorem physical_host (hk : 2 ≤ k) (hn : 0 < n) (hs : 0 ≤ s) (hc : 1 ≤ C)
    (hx : 1 ≤ level n s) (hw : 5 ≤ w) (hw' : 512*((k:ℝ)+1) ≤ (1/2)*w)
    (h₀ : Placement k n t w s (constant k/4) C) :
    ∃ (m : ℕ) (f : Fin n ≃ (Board k t w ⊕ Fin m)), k ≤ m ∧
      HardHost (host k t w f) s (factor C k) (recallFee k t w (1/2)) (precisionFee k t w (1/2)) := by
  let m := n-Fintype.card (Board k t w)
  have ha := names_fit hk hw h₀.names
  have hm : k ≤ m := by unfold m; omega
  have hf : Fintype.card (Fin n) = Fintype.card (Board k t w ⊕ Fin m) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    unfold m; omega
  let f := Fintype.equivOfCardEq hf
  refine ⟨m,f,hm,?_,⟨precision_positive _ _ _ _,compare_errors (by omega) (by omega)
    (by norm_num),enough_budget k hn hs h₀⟩,?_⟩
  · exact graph_occurs (fill_appears (board_appears hk hw)
      (by omega) (by rw [Fintype.card_fin];exact hm)) f
  rintro W ⟨S,hs',he⟩
  exact filled_piece f hk hw (by norm_num) hw' W ⟨S,hs',he.trans (direct_cost hk hc hx h₀)⟩

theorem scaled_input (hk : 2 ≤ k) :
    ∃ c b : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ c*n →
    ∃ (t w m : ℕ) (f : Fin n ≃ (Board k t w ⊕ Fin m)),
      1 ≤ t ∧ 5 ≤ w ∧ k ≤ m ∧ HardHost (host k t w f) s b
        (recallFee k t w (1/2)) (precisionFee k t w (1/2)) := by
  obtain ⟨W,ha⟩ := exists_nat_gt (1024*((k:ℝ)+1))
  have hp := constant_pos (by omega : 0 < k)
  obtain ⟨C,hc,Y,hy,hg⟩ := geometry k (max W 5) (le_refl (1:ℝ)) (by positivity : 0 < constant k/4)
  obtain ⟨c,h₁,h₂,h₃⟩ := large hy
  refine ⟨c,factor C k,h₁,h₂,factor_pos k hc,?_⟩
  filter_upwards [h₃,eventually_ge_atTop (2*k)] with n hn hn'
  intro s hs he
  obtain ⟨hr,hx⟩ := hn s he
  obtain ⟨t,w,ht,hw,h₀⟩ := hg n s hn' hr hx
  obtain ⟨hw₁,hw₂⟩ := max_le_iff.mp hw
  have hw' := Nat.cast_le (α:=ℝ) |>.mpr hw₁
  obtain ⟨m,f,hm,hh⟩ := physical_host hk (by omega) hs hc (hy.trans hx)
    hw₂ (by linarith only [ha,hw']) h₀
  exact ⟨t,w,m,f,by exact_mod_cast ht,hw₂,hm,hh⟩

end
end Robust.Explicit
