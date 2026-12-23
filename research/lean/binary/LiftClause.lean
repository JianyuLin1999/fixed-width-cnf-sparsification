import LiftChoices

/-!
# A violated binary clause must use the two incompatible test positions
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {X Ω : Type*} {f : Ω → X → Bool} {W U S : Finset Ω} {p r : X} {t : X → Bool}

theorem otherLiteral {c : Projected.Clause X} {l : X × Bool} (hw : c.card ≤ 2)
    (hu : U.Nonempty) (hg : ∀ w ∈ U, ∃ k ∈ c, f w k.1 = k.2)
    (hf : ∀ k ∈ c, t k.1 ≠ k.2) (hr : t r = false)
    (hm : ∀ j, j ≠ r → Matches f U j (t j))
    (hl : l ∈ c) (ha : Fixed f U l.1 (t l.1)) : (r,true) ∈ c := by
  have he : (c.erase l).card ≤ 1 := by rw [card_erase_of_mem hl]; omega
  have hx : ∀ w ∈ U, ∃ k ∈ c.erase l, f w k.1 = k.2 := by
    intro w h
    obtain ⟨k,hk,hy⟩ := hg w h
    have hn : k ≠ l := by
      rintro rfl
      exact hf _ hk ((ha w h).symm.trans hy)
    exact ⟨k,mem_erase.mpr ⟨hn,hk⟩,hy⟩
  obtain ⟨u,hu⟩ := hu
  obtain ⟨⟨j,b⟩,hk,_⟩ := hx u hu
  have hk' := (mem_erase.mp hk).2
  have hn : t j ≠ b := hf _ hk'
  have hj : j = r := by
    by_contra h
    obtain ⟨w,hv,hj⟩ := hm j h
    obtain ⟨k,hk₀,hy⟩ := hx w hv
    rw [card_le_one.mp he _ hk₀ _ hk] at hy
    exact hn (hj.symm.trans hy)
  subst j
  cases b
  · exact (hn hr).elim
  exact hk'

/-- Independence of the choice of lifts. A positive pair that holds on every
model has to occur literally if the two sampled zero supports are compatible. -/
theorem positivePair [DecidableEq X] {F : Projected.CNF X} (hw : Projected.Width F 2)
    (hu : U.Nonempty) (hs : S.Nonempty)
    (ha : ∀ w ∈ U, Projected.Sat F (f w)) (hb : ∀ w ∈ S, Projected.Sat F (f w))
    (hp : Fixed f U p false) (hr : Fixed f S r false)
    (hne : p ≠ r) (hc : Compatible f U S p r)
    (hno : ∀ t : X → Bool, t p = false → t r = false → ¬ Projected.Sat F t) :
    {(p,true),(r,true)} ∈ F := by
  obtain ⟨z,hz⟩ := hu
  choose t ht using fun j => choiceAt ⟨z,hz⟩ hs hp hr hc j (f z j)
  have h₁ := (ht p).1 rfl
  have h₂ := (ht r).2.1 rfl
  have hm := fun j => (ht j).2.2.1
  have hn := fun j => (ht j).2.2.2.1
  have hbad := hno t h₁ h₂
  unfold Projected.Sat at hbad
  push Not at hbad
  obtain ⟨c,hh,hf⟩ := hbad
  obtain ⟨l,hl,he⟩ := ha _ hz c hh
  have hU := fun (k : X × Bool) (hk : k ∈ c) =>
    otherLiteral (hw _ hh) ⟨z,hz⟩ (fun w h => ha _ h c hh) hf h₂ hm hk
  have hS := fun (k : X × Bool) (hk : k ∈ c) =>
    otherLiteral (hw _ hh) hs (fun w h => hb _ h c hh) hf h₁ hn hk
  have hk : (p,true) ∈ c := by
    rcases (ht l.1).2.2.2.2 (fun h => hf _ hl (h.trans he)) with h | h
    · exact hS _ (hU _ hl h) (by change Fixed f S r (t r); rwa [h₂])
    exact hS _ hl h
  have hj : (r,true) ∈ c := hU _ hk (by change Fixed f U p (t p); rwa [h₁])
  have heq := eq_of_subset_of_card_le (insert_subset hk (singleton_subset_iff.mpr hj))
    ((hw _ hh).trans (by simp [hne]))
  rwa [heq]

end
end Flagship.Binary.Lift
