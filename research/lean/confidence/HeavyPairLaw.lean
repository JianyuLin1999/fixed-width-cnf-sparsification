import HeavyPairPrice
import HeavyPairCurve

/-!
# Conditional avoidance after the light coordinates are revealed

An activated pair takes precedence over any activated singleton. The
projected pairs and the singleton sites use disjoint coordinates.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}
variable {A B C D : Finset V} {G : Graph V} {s M x : ℝ}

def test (G : Graph V) (C : Finset V) (s : ℝ) (S : Finset V) :=
  okay G S * (exp (-s)+(1-exp (-s))*(if Disjoint C S then 1 else 0))

theorem test_mean (hC : C ⊆ B) (hG : Based G (B \ C)) (w : V → ℝ) (s : ℝ) :
    mean B w s (test G C s) = survive G (B \ C) w s *
      (exp (-s)+(1-exp (-s))*exp (-(s*∑ v ∈ C, w v))) := by
  have hd : Disjoint C (B \ C) := disjoint_sdiff_self_right
  have h := Profile.blocks hd.symm w s (test G C s)
  rw [sdiff_union_of_subset hC] at h
  rw [h,mul_comm,survive,←Profile.times]
  apply Profile.same _ w s
  intro X hx
  let f (Y : Finset V) : ℝ := if Disjoint C Y then 1 else 0
  have hf : mean C w s f = exp (-(s*∑ v ∈ C, w v)) :=
    Profile.missing (show C ⊆ C from Subset.rfl) w s
  have hg : mean C w s (fun Y => exp (-s)*1+(1-exp (-s))*f Y) =
      exp (-s)+(1-exp (-s))*exp (-(s*∑ v ∈ C, w v)) := by
    rw [Profile.linear,fixed,hf,mul_one]
  rw [←hg,mul_comm (mean C _ _ _),←Profile.times]
  apply Profile.same _ w s
  intro Y hy
  simp only [test,okay,separable hG (hd.symm.mono_right hy),disjoint_union_right,
    and_iff_right (hd.mono_right hx),f,mul_one]

theorem test_upper (ht : 0 ≤ t) (hst : s ≤ t) (hw : ∀ v, 0 < w v)
    (hH : ranked H (B ∪ A) (k+2)) (hh : ∀ v ∈ A, 1 ≤ w v)
    (hl : ∀ E ∈ H, (E ∩ B).card ≤ 2) (hn : ¬∃ E ∈ H, E ⊆ A) (S : Finset V) :
    mean A w t (fun X => okay H (S ∪ X)) ≤
      blend t k (test (pairs H A B) (active H A B) s S) := by
  by_cases h : Legal (pairs H A B) S
  · rw [test,okay,if_pos h,one_mul]
    by_cases he : Disjoint (active H A B) S
    · rw [if_pos he,mul_one,add_sub_cancel,blend,mul_one,add_sub_cancel]
      refine le_trans (Profile.monotone ht (fun v _ => (hw v).le) ?_) (fixed A w t 1).le
      intro X _
      unfold okay
      split <;> norm_num
    obtain ⟨i,hi,hS⟩ := not_disjoint_iff.mp he
    obtain ⟨E,hE,hv,hA⟩ := (mem_filter.mp hi).2
    have hsub : E ⊆ S ∪ E.erase i :=
      (insert_erase hv).symm.subset.trans (insert_subset (mem_union_left _ hS) subset_union_right)
    rw [if_neg he,mul_zero,add_zero]
    have he' : miss t 1 ≤ exp (-s) := by
      simpa only [miss,pow_one,sub_sub_cancel] using exp_le_exp.mpr (neg_le_neg hst)
    refine le_trans ?_ (blend_mono ht k he')
    rw [blend_add]
    apply conditional ht hw hh hE hsub hA
    rw [card_erase_of_mem hv]
    have hk := (hH E hE).2.2
    omega
  rw [test,okay,if_neg h,zero_mul,blend,mul_zero,add_zero]
  exact pair_trigger ht hw hH hh hl hn h

end
end Flagship.Containers.Routing.Precision.Heavy
