import Pointing

/-!
# An integral cover in turn designates vertices for every edge
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


theorem sure_edge (ha : E ⊆ W) (a : ℝ) : hit W a {E} = chance a ^ E.card := by
  induction E using Finset.induction_on generalizing W with
  | empty =>
    have hf : okay ({∅} : Graph V) = fun _ => 0 := by
      funext X
      exact if_neg (fun h : Legal ({∅} : Graph V) X => h ∅ (mem_singleton_self _) (empty_subset X))
    rw [hit,hf,law_const,card_empty,pow_zero,sub_zero]
  | @insert v E hv ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp ha
    have hs : E ⊆ W.erase v :=
      fun x hx => mem_erase.mpr ⟨by intro h; exact hv (h ▸ hx),h₂ hx⟩
    have hu : spokes ({insert v E} : Graph V) v = {E} := by
      simp only [spokes,image_singleton,erase_insert hv]
    rw [star_chance h₁ (by simp),hu,ih hs,card_insert_of_notMem hv,pow_succ',mul_comm]

theorem count_edges (hb : Based G W) (a : ℝ) :
    law W a (fun X => (induced G X).card) = bill (chance a) G := by
  have he (X : Finset V) : ((induced G X).card : ℝ) =
      ∑ E ∈ G, fired {E} X := by
    rw [induced,←sum_boole]
    refine sum_congr rfl fun E _ => ?_
    by_cases h : E ⊆ X <;> simp [fired,okay,Legal,h]
  rw [bill_sum]
  refine Eq.trans (b := ∑ E ∈ G, law W a (fired {E})) ?_ ?_
  · simp only [he,law,op,mul_sum]
    rw [sum_comm,sum_div]
  · exact sum_congr rfl fun E hm => by rw [fired_law,sure_edge (hb E hm).2]

theorem payment_heads (hb : Based H W) (hg : Covers G H) :
    ∃ J, Points W H J ∧ ∀ X, (seen W J X).card ≤ (induced G X).card := by
  have hn : ∀ F ∈ G, ∃ v, v ∈ F := fun F hf => (hg.2 F hf).1
  choose z hz using hn
  let J : V → Graph V := fun v => H.filter fun E => ∃ F, ∃ h : F ∈ G, F ⊆ E ∧ z F h = v
  refine ⟨J,⟨?_,?_⟩,?_⟩
  · intro E he
    obtain ⟨F,hf,hs⟩ := hg.1 E he
    exact ⟨_,(hb E he).2 (hs (hz F hf)),mem_filter.mpr ⟨he,F,hf,hs,rfl⟩⟩
  · intro v _ E hm
    obtain ⟨he,F,hf,hs,rfl⟩ := mem_filter.mp hm
    exact ⟨hs (hz F hf),he⟩
  · intro X
    have hw (v : V) (hv : v ∈ seen W J X) :
        ∃ F, ∃ h : F ∈ G, F ⊆ X ∧ z F h = v := by
      have hh := (mem_filter.mp hv).2
      unfold Legal at hh
      push Not at hh
      obtain ⟨E,hm,hs⟩ := hh
      obtain ⟨_,F,hf,h₁,h₂⟩ := mem_filter.mp hm
      exact ⟨F,hf,h₁.trans hs,h₂⟩
    choose! f hf using hw
    have hm (v : V) (hv : v ∈ seen W J X) : f v ∈ induced G X := by
      obtain ⟨h,h₁,-⟩ := hf v hv
      exact mem_filter.mpr ⟨h,h₁⟩
    refine card_le_card_of_injOn f (fun v hv => hm v hv) ?_
    intro v hv w hw
    obtain ⟨h,-,e⟩ := hf v hv
    obtain ⟨h',-,e'⟩ := hf w hw
    intro hh
    have hh' : z (f v) h = z (f w) h' := by simp only [hh]
    exact e.symm.trans (hh'.trans e')

theorem orient_cover (ha : 0 ≤ a) (hb : Based H W) (hg : Covers G H) :
    ∃ J, Points W H J ∧ charge W a J ≤ bill (chance a) G := by
  obtain ⟨J,hj,hs⟩ := payment_heads hb hg
  rw [←count_edges (on_cover hb hg)]
  exact ⟨J,hj,law_mono ha (fun X _ => Nat.cast_le.mpr (hs X))⟩



end
end Flagship.Containers.Routing
