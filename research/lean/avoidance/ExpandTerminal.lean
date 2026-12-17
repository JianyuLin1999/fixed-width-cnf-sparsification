import ExpandCover

/-!
# A cover from a bound on the one-point boundary
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem terminal (hq : 0 < q) (hM : 0 ≤ M) (hm : M ≤ 2^l)
    (hc : 0 ≤ c) (hc' : 4*c ≤ 1) (hn : Sparse K W b c q) (hl : Legal K ∅)
    (hr : ranked H W (2^h)) (hg : Guards K ∅ H)
    (hb : b+c*((steps l h:ℝ)*(512*q*W.card)) ≤ M/4) :
    ∃ G, Covers G H ∧ bill q G ≤ M := by
  obtain ⟨r,hr',ht⟩ := make_plan hm h
  have hy : ranked H W r := fun E he =>
    ⟨(hr E he).1,(hr E he).2.1,(hr E he).2.2.trans hr'⟩
  obtain ⟨G,hg',he⟩ := execute hq le_rfl hc hc' hn hM ht hy hg (empty_subset _) hl
    (by rw [card_empty,Nat.cast_zero];linarith)
  exact ⟨G,hg',he.trans (by linarith [show 0 ≤ (1/2:ℝ)^r*M by positivity])⟩

def Quiet (K : Graph V) (W : Finset V) (D : ℝ) : Prop :=
  ∀ T ⊆ W, Legal K T → (blocked K W T).card ≤ D*T.card

def Protects (K H : Graph V) (W : Finset V) : Prop :=
  ∀ T ⊆ W, Legal K T → Legal H T

theorem quiet_cost (hq : 0 < q) (hd : 0 < δ) (hm : δ*q*W.card ≤ 2^l)
    (hh : 1 ≤ h) (hd' : δ ≤ 1)
    (hn : Quiet K W (δ/(2048*steps l h*q))) (hl : Legal K ∅)
    (hr : ∀ E ∈ H, E.card ≤ 2^h) (hg : Protects K H W) :
    Costs q δ (induced H W) W := by
  have ht : (1:ℝ) ≤ steps l h := by exact_mod_cast hh.trans (steps_ge l h)
  have hp : (0:ℝ) < steps l h := by linarith
  have hs : Sparse K W 0 (δ/(2048*steps l h)) q := by
    intro T hw hl'
    refine (mul_le_mul_of_nonneg_left (hn _ hw hl') hq.le).trans_eq ?_
    field_simp;ring
  have hc' : 4*(δ/(2048*steps l h)) ≤ 1 := by
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith
  have hH : ranked (induced H W) W (2^h) := by
    intro E he
    obtain ⟨he,hew⟩ := mem_filter.mp he
    exact ⟨sdiff_nonempty.mpr ((hg _ (empty_subset _) hl) E he) |>.mono sdiff_subset,
      hew,hr E he⟩
  have hg' : Guards K ∅ (induced H W) := by
    intro X hx E he he'
    obtain ⟨he,hew⟩ := mem_filter.mp he
    exact hg _ hew (hx.mono (he'.trans subset_union_right)) E he Subset.rfl
  exact terminal hq (by positivity) hm (by positivity) hc' hs hl hH hg'
    (by field_simp;ring_nf;exact le_rfl)

end
end Flagship.Containers.Routing.Expansion
