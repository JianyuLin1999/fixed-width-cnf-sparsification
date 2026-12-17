import AxisSpectrum

/-!
# Lines and their intersections in the point space
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {v w z x y : Point p K} {i j : ZMod p} {D : Finset (ZMod p)}

def label (j : ZMod p) (v : Point p K) : Point p K := v - v 0 • direction K j

def line (j : ZMod p) (v : Point p K) := univ.filter fun z => label j z = label j v

theorem line_mem : z ∈ line i v ↔ label i z = label i v := by simp [line]

theorem label_translate (j : ZMod p) (v : Point p K) (a : ZMod p) :
    label j (v + a • direction K j) = label j v := by
  have he : (v + a • direction K j) 0 = v 0 + a := by simp [direction]
  rw [label,he,add_smul,label]
  abel

theorem label_add (j : ZMod p) (v : Point p K) :
    label j (v + direction K j) = label j v := by
  simpa only [one_smul] using label_translate j v 1

theorem shift (h : label i v = label i w) :
    v-w = (v 0-w 0) • direction K i := by
  rw [sub_smul]
  unfold label at h
  exact sub_eq_sub_iff_sub_eq_sub.mp h

theorem vertical (h : label i v = label i w) (he : v 0 = w 0) : v = w := by
  apply sub_eq_zero.mp
  rw [shift h,he,sub_self,zero_smul]

theorem line_size (i : ZMod p) (v : Point p K) : (line i v).card = p := by
  refine Eq.trans ?_ ((card_univ (α:=ZMod p)).trans (ZMod.card p))
  apply card_bij (fun z _ => z 0)
  · exact fun _ _ => mem_univ _
  · exact fun _ hz _ hy he => vertical ((line_mem.mp hz).trans (line_mem.mp hy).symm) he
  intro a _
  refine ⟨v + (a-v 0) • direction K i,line_mem.mpr (label_translate ..),?_⟩
  simp [direction]

theorem unique_axis (hk : 0 < K) (hv : v ≠ w)
    (hi : label i v = label i w) (hj : label j v = label j w) : i = j := by
  have h0 := sub_ne_zero.mpr (fun he => hv (vertical hi he))
  apply mul_left_cancel₀ h0
  have he := congrFun ((shift hi).symm.trans (shift hj)) (⟨1,by omega⟩ : Fin (K+1))
  simpa only [Pi.smul_apply,smul_eq_mul,direction,pow_one] using he

theorem unique_point (hk : 0 < K) (hij : i ≠ j)
    (hi : label i v = label i w) (hj : label j v = label j w) : v = w :=
  by_contra (fun h => hij (unique_axis hk h hi hj))

theorem crossing (hk : 0 < K) (h : label i v ≠ label i w) (j : ZMod p) :
    (line i v ∩ line j w).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hy
  have hij : i ≠ j := by
    rintro rfl
    exact h ((line_mem.mp h₁).symm.trans (line_mem.mp h₂))
  exact unique_point hk hij ((line_mem.mp h₁).trans (line_mem.mp h₃).symm)
    ((line_mem.mp h₂).trans (line_mem.mp h₄).symm)

end
end Flagship.Folded
