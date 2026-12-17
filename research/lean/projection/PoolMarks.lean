import CyclePools

/-!
# Recording which slot uses a given pool
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g : ℕ} {z : Plan r d w}

abbrev Marks (r d g : ℕ) := Pool r d → Option (Fin g)

def role (z : Plan r d w) (p : Pool r d) : Option (Fin w) :=
  if h : ∃ i, p = pool (z i) p.1 then some h.choose else none

theorem role_iff (hz : z ∈ plans r d w) (p : Pool r d) (i : Fin w) :
    role z p = some i ↔ p = pool (z i) p.1 := by
  unfold role
  split_ifs with h
  · constructor
    · intro he
      simpa only [Option.some.inj he] using h.choose_spec
    intro he
    exact congrArg some (different_slots hz (h.choose_spec.symm.trans he))
  exact iff_of_false (by simp) (fun he => h ⟨i,he⟩)

theorem role_pool (hz : z ∈ plans r d w) (i : Fin w) (j : Fin r) :
    role z (pool (z i) j) = some i := (role_iff hz _ _).mpr rfl

def marks (z : Plan r d w) (x : Word r g w) (p : Pool r d) :=
  (role z p).bind fun i => x i p.1

theorem marks_pool (hz : z ∈ plans r d w) (x : Word r g w) (i : Fin w) (j : Fin r) :
    marks z x (pool (z i) j) = x i j := by simp [marks,role_pool hz]

theorem marks_inj (hz : z ∈ plans r d w) :
    Function.Injective (marks z (g:=g)) := by
  intro x y h
  funext i j
  rw [← marks_pool hz x i j,h,marks_pool hz]

theorem marks_exact (hz : z ∈ plans r d w) (m : Marks r d g)
    (hm : ∀ p, role z p = none → m p = none) :
    ∃ x : Word r g w, marks z x = m := by
  refine ⟨fun i j => m (pool (z i) j),?_⟩
  funext p
  cases h : role z p with
  | none => simp [marks,h,hm _ h]
  | some i =>
    have he := (role_iff hz _ _).mp h
    simp only [marks,h,Option.bind_some]
    exact congrArg m he.symm

def onPoints (m : Marks r d g) : Finset (Core r d g) :=
  univ.filter fun a => ∀ i, m (pool a.1 i) = some (a.2 i)

theorem mark_labels (hr : 0 < r) (hz : z ∈ plans r d w) (x : Word r g w) :
    onPoints (marks z x) = active z x := by
  ext a
  rw [onPoints,mem_filter,active_mem]
  constructor
  · rintro ⟨_,h⟩
    have hrole (i : Fin r) : ∃ j, role z (pool a.1 i) = some j := by
      cases h₁ : role z (pool a.1 i) with
      | none =>
        have hh := h i
        simp [marks,h₁] at hh
      | some j => exact ⟨j,rfl⟩
    choose f hf using hrole
    have he (i : Fin r) : pool a.1 i = pool (z (f i)) i := (role_iff hz _ _).mp (hf i)
    obtain ⟨j,hj,_⟩ := unmixed hr hz he
    refine ⟨j,hj,?_⟩
    funext i
    rw [← marks_pool hz x j i,hj,h]
    rfl
  rintro ⟨j,hj,hh⟩
  refine ⟨mem_univ _,?_⟩
  intro i
  rw [← hj,marks_pool hz,hh]
  rfl

end
end Robust.Design
