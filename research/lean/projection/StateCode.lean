import CanonicalStates

/-!
# Encoding arbitrary pairwise admissible zero sets
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

variable {Z : Zeros r d g w l}

def occupied (Z : Zeros r d g w l) (u : Hidden r d w) (t : Fin l) :=
  ∃ a : State r d w, owner a = u ∧ Sum.inl (a,t) ∈ Z

theorem has_marks (h : OK Z) :
    ∃ m : Marks r d g, ∀ p j, m p = some j ↔ Sum.inr (p,j) ∈ Z := by
  have ht (p : Pool r d) : ∃ m : Option (Fin g), ∀ j, m = some j ↔ Sum.inr (p,j) ∈ Z := by
    by_cases he : ∃ j, Sum.inr (p,j) ∈ Z
    · obtain ⟨i,hi⟩ := he
      refine ⟨some i,fun j => ⟨?_,fun hj => congrArg some (h _ hi _ hj rfl)⟩⟩
      intro hj
      rwa [← Option.some.inj hj]
    exact ⟨none,fun j => iff_of_false (by simp) (fun hj => he ⟨j,hj⟩)⟩
  choose m hm using ht
  exact ⟨m,hm⟩

theorem has_guesses (hr : 0 < r) (h : OK Z) :
    ∃ f : Guess r d w, ∀ u a t, owner a = u → Sum.inl (a,t) ∈ Z → f u = a := by
  have ht (u : Hidden r d w) :
      ∃ s : State r d w, ∀ a t, owner a = u → Sum.inl (a,t) ∈ Z → s = a := by
    by_cases he : ∃ t, occupied Z u t
    · obtain ⟨t,b,hb,h'⟩ := he
      exact ⟨b,fun a _ ha h'' => (h _ h' _ h'').1 (hb.trans ha.symm)⟩
    exact ⟨.inr ((⟨0,hr⟩,0),none),fun a t ha ht => (he ⟨t,a,ha,ht⟩).elim⟩
  choose f hf using ht
  exact ⟨f,hf⟩

theorem has_code (hr : 0 < r) (h : OK Z) :
    ∃ (f : Guess r d w) (b : Flags r d w l) (m : Marks r d g),
      Z = frame f b m ∧ (Total b → Section f) := by
  obtain ⟨m,hm⟩ := has_marks h
  obtain ⟨f,hf⟩ := has_guesses hr h
  let b : Flags r d w l := fun u => univ.filter (occupied Z u)
  refine ⟨f,b,m,?_,?_⟩
  · ext v
    rcases v with (⟨a,t⟩|⟨p,j⟩)
    · rw [frame_state]
      refine ⟨fun ht => ⟨hf _ _ _ rfl ht,mem_filter.mpr ⟨mem_univ _,a,rfl,ht⟩⟩,?_⟩
      rintro ⟨he,hb⟩
      obtain ⟨s,hs,h'⟩ := (mem_filter.mp hb).2
      rwa [← he,hf _ _ _ hs h']
    rw [frame_point,hm]
  intro hb u
  obtain ⟨t,ht⟩ := hb u
  obtain ⟨s,hs,h'⟩ := (mem_filter.mp ht).2
  rwa [hf _ _ _ hs h']

end
end Robust.Design
