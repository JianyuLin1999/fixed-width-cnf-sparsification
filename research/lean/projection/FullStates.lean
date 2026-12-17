import PositiveBlock

/-!
# Fully selected hidden positions
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l : ℕ} {f f' : Guess r d w} {b b' : Flags r d w l} {m m' : Marks r d g}

def Total (b : Flags r d w l) := ∀ u, (b u).Nonempty
def Section (f : Guess r d w) := ∀ u, owner (f u) = u

def normal (z : Plan r d w) : Guess r d w :=
  Sum.elim (fun i => .inl (i,z i)) (fun p => .inr (p,role z p))

theorem normal_section (z : Plan r d w) : Section (normal z) := by
  intro u
  cases u <;> rfl

theorem normal_inj : Function.Injective (normal (r:=r) (d:=d) (w:=w)) := by
  intro z y h
  exact funext fun i => congrArg Prod.snd (Sum.inl.inj (congrFun h (.inl i)))

theorem Section.present (hf : Section f) (b : Flags r d w l) (m : Marks r d g)
    (u : Hidden r d w) {t : Fin l} (ht : t ∈ b u) :
    Sum.inl (f u,t) ∈ frame f b m := by
  rw [frame_state,hf]
  exact ⟨rfl,ht⟩

theorem frame_inj (hf : Section f) (hb : Total b)
    (h : frame f b m = frame f' b' m') :
    f = f' ∧ b = b' ∧ m = m' := by
  have he : f = f' := by
    funext u
    obtain ⟨t,ht⟩ := hb u
    have hx := hf.present b m u ht
    rw [h,frame_state,hf] at hx
    exact hx.1.symm
  subst f'
  refine ⟨rfl,?_,?_⟩
  · funext u
    ext t
    have hh : Sum.inl (f u,t) ∈ frame f b m ↔ Sum.inl (f u,t) ∈ frame f b' m' := by rw [h]
    simpa only [frame_state,hf u,eq_self,true_and] using hh
  funext p
  have hh (t) : m p = some t ↔ m' p = some t := by rw [← frame_point (f:=f) (b:=b),h,frame_point]
  cases he₁ : m p with
  | none =>
    cases he₂ : m' p with
    | none => rfl
    | some j => exact he₁.symm.trans ((hh j).mpr he₂)
  | some j => exact ((hh j).mp he₁).symm

theorem full_agrees (hf : Section f) (hb : Total b) (h : OK (frame f b m))
    (u v : Hidden r d w) : agrees (f u) (f v) := by
  obtain ⟨i,hi⟩ := hb u
  obtain ⟨j,hj⟩ := hb v
  exact (h _ (hf.present b m u hi) _ (hf.present b m v hj)).2

theorem full_permits (hf : Section f) (hb : Total b) (h : OK (frame f b m))
    (u : Hidden r d w) (p : Pool r d) {j : Fin g} (hj : m p = some j) :
    permits (f u) p := by
  obtain ⟨i,hi⟩ := hb u
  exact h _ (hf.present b m u hi) _ (frame_point.mpr hj)

theorem make_ok (ha : ∀ u v, agrees (f u) (f v))
    (hc : ∀ u p j, m p = some j → permits (f u) p) (b : Flags r d w l) :
    OK (frame f b m) := by
  rintro (⟨a,i⟩ | ⟨p,i⟩) hi (⟨s,j⟩ | ⟨p',j⟩) hj
  · obtain ⟨he,_⟩ := frame_state.mp hi
    obtain ⟨he',_⟩ := frame_state.mp hj
    exact ⟨fun h => he.symm.trans ((congrArg f h).trans he'),by
      simpa only [he,he'] using ha (owner a) (owner s)⟩
  · obtain ⟨he,_⟩ := frame_state.mp hi
    have ht := hc (owner a) p' j (frame_point.mp hj)
    rw [he] at ht
    exact ht
  · trivial
  · intro h
    subst p'
    exact Option.some.inj ((frame_point.mp hi).symm.trans (frame_point.mp hj))

end
end Robust.Design
