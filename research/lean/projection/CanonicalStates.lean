import FullStates

/-!
# Exact reconstruction when every hidden position is represented
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

variable {z : Plan r d w} {f : Guess r d w} {b : Flags r d w l} {m : Marks r d g}

def build (z : Plan r d w) (b : Flags r d w l) (x : Word r g w) :=
  frame (normal z) b (marks z x)

theorem build_labels (hr : 0 < r) (hz : z ∈ plans r d w) (b : Flags r d w l)
    (x : Word r g w) : label (build z b x) = active z x := by
  rw [build,frame_labels,mark_labels hr hz]

theorem build_ok (hz : z ∈ plans r d w) (b : Flags r d w l) (x : Word r g w) :
    OK (build z b x) := by
  apply make_ok
  · rintro (i | p) (j | q)
    · exact plan_ok.mp hz i j
    · exact role_iff hz q i
    · trivial
    · trivial
  rintro (i | p) q j h
  · trivial
  intro he hnone
  subst q
  change role z p = none at hnone
  simp [marks,hnone] at h

theorem addr_of_section (hf : Section f) (i : Fin w) :
    ∃ a : Tag r d, f (.inl i) = .inl (i,a) := by
  have hh := hf (.inl i)
  cases h : f (.inl i) with
  | inl v =>
    rw [h] at hh
    exact ⟨v.2,congrArg Sum.inl (Prod.ext (Sum.inl.inj hh) rfl)⟩
  | inr v =>
    rw [h] at hh
    contradiction

theorem role_of_section (hf : Section f) (p : Pool r d) :
    ∃ i : Option (Fin w), f (.inr p) = .inr (p,i) := by
  have hh := hf (.inr p)
  cases h : f (.inr p) with
  | inr v =>
    rw [h] at hh
    exact ⟨v.2,congrArg Sum.inr (Prod.ext (Sum.inr.inj hh) rfl)⟩
  | inl v =>
    rw [h] at hh
    contradiction

theorem from_section (hf : Section f) (hb : Total b) (h : OK (frame f b m)) :
    ∃ z ∈ plans r d w, f = normal z := by
  choose z hz using addr_of_section hf
  have hp : z ∈ plans r d w := by
    apply plan_ok.mpr
    intro i j
    have hh := full_agrees hf hb h (.inl i) (.inl j)
    rw [hz,hz] at hh
    exact hh
  refine ⟨z,hp,?_⟩
  funext u
  cases u with
  | inl i => exact hz i
  | inr p =>
    obtain ⟨a,ha⟩ := role_of_section hf p
    have ht (i) : a = some i ↔ role z p = some i := by
      have hh := full_agrees hf hb h (.inl i) (.inr p)
      rw [hz,ha] at hh
      rw [role_iff hp]
      exact hh
    have he : role z p = a := by
      cases a with
      | some i => exact (ht i).mp rfl
      | none =>
        cases h' : role z p with
        | none => rfl
        | some i => exact ((ht i).mpr h').symm
    rw [ha,← he]
    rfl

theorem reconstruct (hf : Section f) (hb : Total b) (h : OK (frame f b m)) :
    ∃ z ∈ plans r d w, ∃ x : Word r g w, frame f b m = build z b x := by
  obtain ⟨z,hz,rfl⟩ := from_section hf hb h
  have hm (p : Pool r d) (hp : role z p = none) : m p = none := by
    cases h' : m p with
    | none => rfl
    | some j => exact (full_permits hf hb h (.inr p) p h' rfl hp).elim
  obtain ⟨x,hx⟩ := marks_exact hz m hm
  exact ⟨z,hz,x,by rw [build,hx]⟩

end
end Robust.Design
