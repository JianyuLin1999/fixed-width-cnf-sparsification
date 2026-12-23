import DegreeJoin

/-!
# A cover estimate in terms of the maximum degree, with unrestricted rank
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

/-- A set of short edges of arbitrary degree may be present. -/
theorem mixed (hb : Based H W) (hm : 0 < m) (hq : 0 < q)
    (ha : 4*(m:ℝ)*q ≤ a) (ha' : a ≤ 1)
    (ht : Thin (H.filter fun E => m < E.card) q a 1) :
    Pays H W q a (a/(4*q)) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  let A := H.filter fun E => ¬m < E.card
  let B := H.filter fun E => m < E.card
  have hs : A ∪ B = H := (union_comm _ _).trans (filter_union_filter_not_eq _ _)
  have hr : ranked A W m := by
    intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    exact ⟨(hb E h).1,(hb E h).2,le_of_not_gt h'⟩
  have hl := short hr hm hq (by linarith [show 0 ≤ (m:ℝ)*q by positivity] :
    3*(m:ℝ)*q ≤ a)
  have h : Based (A ∪ B) W := hs.symm ▸ hb
  have hn : Thin B q a (1/1) := by simpa [B] using ht
  have he := blend hp ha' hq (by norm_num) one_pos h hl hn
  rw [hs,show (3:ℝ)+1=4 by norm_num] at he
  exact he

theorem price (hb : Based H W) (hm : 0 < m) (hd : Bounded H (m^m))
    (hq : 0 < q) (ha : 4*(m:ℝ)*q ≤ a) (ha' : a ≤ 1) :
    Pays H W q a (a/(4*q)) :=
  mixed hb hm hq ha ha' (capped hm (hd.sub (filter_subset _ _))
    (fun _ he => (mem_filter.mp he).2) hq ha)

omit [DecidableEq V] in
theorem extend (hb : Based H W) (ha : 0 ≤ a)
    (hA : A ⊆ H) (hc : ∀ E ∈ H, ∃ F ∈ A, F ⊆ E)
    (h : Pays A W q a x) : Pays H W q a x := by
  obtain ⟨G,hg,hu⟩ := h
  refine ⟨G,⟨?_,?_⟩,hu.trans (subset_loss ha hb hA)⟩
  · intro E he
    obtain ⟨F,hf,hs⟩ := hc E he
    obtain ⟨I,hI,hIF⟩ := hg.1 F hf
    exact ⟨I,hI,hIF.trans hs⟩
  · intro E he
    obtain ⟨hn,F,hf,hs⟩ := hg.2 E he
    exact ⟨hn,F,hA hf,hs⟩

theorem minimal (hb : Based H W) (hm : 0 < m) (hd : Bounded (trim H) (m^m))
    (hq : 0 < q) (ha : 4*(m:ℝ)*q ≤ a) (ha' : a ≤ 1) :
    Pays H W q a (a/(4*q)) :=
  extend hb (le_trans (by positivity) ha) (trim_subset _) (trim_cover _)
    (price (fun E he => hb E (trim_subset _ he)) hm hd hq ha ha')

end
end Flagship.Containers.Routing.Degree
