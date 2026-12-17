import ConfidenceRename

/-!
# Exact products on disjoint blocks
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}

theorem disjoint_rank (hr : ranked H W k) (hr' : ranked G U k) :
    ranked (H ∪ G) (W ∪ U) k := by
  intro E he
  rcases mem_union.mp he with h|h
  · exact ⟨(hr E h).1,(hr E h).2.1.trans subset_union_left,(hr E h).2.2⟩
  exact ⟨(hr' E h).1,(hr' E h).2.1.trans subset_union_right,(hr' E h).2.2⟩

theorem disjoint_cost (hb : Based H W) (hb' : Based G U) (hd : Disjoint W U)
    (hc : Costly H w a) (hc' : Costly G w b) (hw : ∀ v, 0 < w v) :
    Costly (H ∪ G) w (a+b) := by
  intro A ha
  let B := A.filter (fun F => F ⊆ W)
  let C := A.filter (fun F => F ⊆ U)
  have hh : Hits B H := by
    constructor
    · intro E he
      obtain ⟨F,hf,hs⟩ := ha.1 E (mem_union_left _ he)
      exact ⟨F,mem_filter.mpr ⟨hf,hs.trans (hb E he).2⟩,hs⟩
    exact fun F hf => ha.2 F (mem_filter.mp hf).1
  have hi : Hits C G := by
    constructor
    · intro E he
      obtain ⟨F,hf,hs⟩ := ha.1 E (mem_union_right _ he)
      exact ⟨F,mem_filter.mpr ⟨hf,hs.trans (hb' E he).2⟩,hs⟩
    exact fun F hf => ha.2 F (mem_filter.mp hf).1
  have hx : Disjoint B C := by
    rw [disjoint_left]
    intro F hf hf'
    obtain ⟨v,hv⟩ := hh.2 F hf
    exact disjoint_left.mp hd ((mem_filter.mp hf).2 hv) ((mem_filter.mp hf').2 hv)
  apply le_trans (add_le_add (hc B hh) (hc' C hi))
  unfold Fragments.price
  rw [←sum_union hx]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun _ _ _ => prod_nonneg (fun v _ => (hw v).le))

theorem separable (hb : Based H W) (hd : Disjoint W Y) (X : Finset V) :
    Legal H (X ∪ Y) ↔ Legal H X := by
  constructor
  · exact fun h E he hs => h E he (hs.trans subset_union_left)
  intro h E he hs
  apply h E he
  intro v hv
  exact (mem_union.mp (hs hv)).resolve_right (disjoint_left.mp hd ((hb _ he).2 hv))

theorem disjoint_law (hb : Based H W) (hb' : Based G U) (hd : Disjoint W U)
    (w : V → ℝ) (t : ℝ) :
    survive (H ∪ G) (W ∪ U) w t = survive H W w t * survive G U w t := by
  unfold survive
  rw [Profile.blocks hd,mul_comm,←Profile.times]
  apply Profile.same _ w t
  intro X hx
  rw [mul_comm,←Profile.times]
  apply Profile.same _ w t
  intro Y hy
  have hh : Legal (H ∪ G) (X ∪ Y) ↔ Legal H (X ∪ Y) ∧ Legal G (X ∪ Y) := by
    simp only [Legal,mem_union];aesop
  rw [separable hb (hd.mono_right hy),union_comm X Y,separable hb' (hd.symm.mono_right hx)] at hh
  rw [union_comm X Y]
  simp only [okay,hh]
  split_ifs <;> simp_all

end
end Flagship.Containers.Routing.Precision
