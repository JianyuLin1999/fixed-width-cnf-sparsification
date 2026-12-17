import DualTemplate
import BlockPower

/-!
# A template as a list of admissible addresses

The alphabet is restricted to diagonal addresses. Compatible addresses
are distinct in both halves of every coordinate.
-/
namespace Robust.Design
open Finset Mixing
open scoped Classical
noncomputable section

abbrev Tag (r d : ℕ) := ↥(diagonal r d)
abbrev Plan (r d w : ℕ) := Fin w → Tag r d

variable {r d w : ℕ}

def erase (z : Plan r d w) : Fin w → Address r d := fun i => (z i).val

theorem erase_inj : Function.Injective (erase (r:=r) (d:=d) (w:=w)) := by
  intro x y h
  exact funext fun i => Subtype.ext (congrFun h i)

def plans (r d w : ℕ) : Finset (Plan r d w) :=
  univ.filter fun z => Legal compatible (erase z)

theorem plan_ok {z : Plan r d w} : z ∈ plans r d w ↔ Legal compatible (erase z) := by
  simp [plans]

theorem plan_image (r d w : ℕ) :
    (plans r d w).image erase = template r d w := by
  ext z
  rw [mem_image,mem_template]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨plan_ok.mp hz,fun i => (z i).property⟩
  rintro ⟨h,h'⟩
  exact ⟨fun i => ⟨z i,h' i⟩,plan_ok.mpr h,rfl⟩

theorem plans_nonempty (hd : 18*rank r w ≤ d) (hw : 0 < w) :
    (plans r d w).Nonempty := by
  have h := template_nonempty hd hw
  rw [← plan_image] at h
  exact image_nonempty.mp h

theorem relation {z : Plan r d w} (hz : z ∈ plans r d w) (i j : Fin w) (t : Fin r) :
    ((z i).val t).1 ⬝ᵥ ((z j).val t).2 = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    exact mem_diagonal.mp (z i).property t
  exact (plan_ok.mp hz j i (Ne.symm h) t).1

theorem first_ne {z : Plan r d w} (hz : z ∈ plans r d w) {i j : Fin w} (h : i ≠ j)
    (t : Fin r) : ((z i).val t).1 ≠ ((z j).val t).1 := by
  intro he
  have h₁ := relation hz i j t
  rw [if_neg h,he,relation hz j j t,if_pos rfl] at h₁
  exact one_ne_zero h₁

theorem plan_inj (hr : 0 < r) {z : Plan r d w} (hz : z ∈ plans r d w) :
    Function.Injective z := by
  intro i j he
  by_contra h
  exact first_ne hz h ⟨0,hr⟩ (by rw [he])

theorem tag_bound (hd : 1 ≤ d) (r : ℕ) :
    size (Address r d) ≤ 4^r * size (Tag r d) := by
  simpa only [Tag,size,Fintype.card_coe] using diagonal_bound hd r

theorem tag_pos (hd : 1 ≤ d) (r : ℕ) : 0 < size (Tag r d) := by
  simpa only [Tag,size,Fintype.card_coe] using diagonal_pos hd r

theorem plan_moment (hd : 18*rank r w ≤ d) (hw : 0 < w)
    {f : Tag r d → ℝ} (hf : UnitWeight f) {a : ℝ} (ha : 0 ≤ a)
    (h : (∑ x, f x) ≤ (1-a)*size (Tag r d)) :
    (∑ z ∈ plans r d w, ∏ i, f (z i)) ≤
      Real.exp ((w:ℝ)*(Mixing.slack w-a)) * (plans r d w).card := by
  let g := fun x => if hx : x ∈ diagonal r d then f ⟨x,hx⟩ else 0
  have hg : UnitWeight g := by
    intro x
    unfold g
    split
    · apply hf
    norm_num
  have he : ∑ x ∈ diagonal r d, g x = ∑ x, f x := by
    rw [← sum_attach]
    exact sum_congr rfl fun x _ => dif_pos x.property
  have hs : (∑ x ∈ diagonal r d, g x) ≤ (1-a)*(diagonal r d).card := by
    rw [he]
    simpa only [Tag,size,Fintype.card_coe] using h
  have hh := template_bound hd hw hg ha hs
  rw [← plan_image,card_image_of_injective _ erase_inj,sum_image erase_inj.injOn] at hh
  simpa only [erase,g,dif_pos (Subtype.property _)] using hh

end
end Robust.Design
