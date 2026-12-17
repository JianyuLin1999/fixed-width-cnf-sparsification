import LatentFrame

/-!
# The visible point coordinates and the live labels of one block
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


def points (k d g w l : ℕ) : Zeros k d g w l :=
  (univ : Finset (Pool k d × Fin g)).image Sum.inr

def visible : Mode k d g w l → Zeros k d g w l
  | .inl _ => points k d g w l
  | .inr _ => ∅

def live : Mode k d g w l → Finset (Fin w)
  | .inl _ => univ
  | .inr _ => ∅

def cores : Mode k d g w l → Fin w → Zeros k d g w l
  | .inl m => fun i => coreSet (m.2.1 i,m.2.2 i)
  | .inr _ => fun _ => ∅

def sites (m : Mode k d g w l) := (live m).biUnion (cores m)

theorem seed_plan {m : Seed k d g w l} (hm : m ∈ seeds k d g w l) :
    m.2.1 ∈ plans k d w := (mem_product.mp (mem_product.mp hm).2).1

theorem separated {m : Mode k d g w l} (hm : m ∈ modes k d g w l) :
    (↑(live m) : Set (Fin w)).PairwiseDisjoint (cores m) := by
  intro i hi j _ hij
  cases m with
  | inr _ => exact (notMem_empty i hi).elim
  | inl m =>
    have hz := seed_plan (inl_mem_disjSum.mp hm)
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    obtain ⟨b,_,he⟩ := mem_image.mp hv'
    exact hij (different_slots hz (congrArg Prod.fst (Sum.inr.inj he.symm)))

theorem reveal_at {m : Seed k d g w l} (hm : m ∈ seeds k d g w l)
    (a : Masks (Fin w) k) (i : Fin w) (j : Fin k) :
    point (m.2.1 i,m.2.2 i) j ∈ assemble m a ↔ j ∈ a i := by
  have hz := seed_plan hm
  rw [point,assemble,build,frame_point,marks_pool hz]
  by_cases h : j ∈ a i <;> simp [wordsOf,reveal,h]

theorem zero_point {m : Seed k d g w l} (hm : m ∈ seeds k d g w l)
    {a : Masks (Fin w) k} {p : Pool k d} {j : Fin g} (hv : Sum.inr (p,j) ∈ assemble m a) :
    ∃ i, point (w:=w) (l:=l) (m.2.1 i,m.2.2 i) p.1 = Sum.inr (p,j) := by
  have hz := seed_plan hm
  rw [assemble,build,frame_point,marks] at hv
  cases h : role m.2.1 p with
  | none => simp [h] at hv
  | some i =>
    have he := (role_iff hz _ _).mp h
    have ha : m.2.2 i p.1 = j := by
      by_cases hi : p.1 ∈ a i <;> simp [h,wordsOf,reveal,hi] at hv
      exact hv
    exact ⟨i,by rw [point]; simp only [he.symm,ha]⟩

theorem display_local {m : Mode k d g w l} (hm : m ∈ modes k d g w l) :
    Display (visible m) (sites m) (live m) (cores m) (output m) := by
  cases m with
  | inr Z =>
    refine ⟨by simp [visible],by simp [live],by simp [live],?_⟩
    exact fun _ _ _ h₁ h₂ => (h₂ h₁).elim
  | inl m =>
    have hz := inl_mem_disjSum.mp hm
    refine ⟨?_,?_,?_,?_⟩
    · intro a v hv
      simp only [mem_inter] at hv
      obtain ⟨h₁,h₂⟩ := hv
      obtain ⟨⟨p,j⟩,_,rfl⟩ := mem_image.mp h₂
      obtain ⟨i,he⟩ := zero_point hz h₁
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨_,mem_univ _,he⟩⟩
    · intro i _ v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    · intro i _
      refine ⟨_,?_,fun a j => reveal_at hz a i j⟩
      ext; simp [cores,coreSet]
    intro a b v hv hn
    rcases v with ⟨s,j⟩|⟨p,j⟩
    · simp only [output,assemble,build,frame_state] at hv hn
      exact (hn hv).elim
    obtain ⟨i,he⟩ := zero_point hz hv
    refine ⟨i,mem_univ _,mem_image.mpr ⟨_,mem_univ _,he⟩,fun hh => hn ?_⟩
    rw [← he,output,reveal_at hz,← hh,← reveal_at hz,he]
    exact hv

end
end Robust.Explicit
