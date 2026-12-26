import SplitWidthStructure
import SplitFour

/-!
# A selected subfamily is still realized by minimum covers

Delete its common core, together with all edges meeting the core.
The residual covers remain distinct. Adding back the deleted singleton
tests shows that no cheaper cover exists on the residual graph.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ} {v₀ : V}
variable {f : I → Finset V} {P Q R J : Finset I} {i j k l o : I}
variable {H : Graph V} {r : ℕ}

theorem Failure.left_gt (a : Failure W w f T J m) :
    (m:ℝ) < left W w f T J := by
  by_contra! he
  have h := (a.fam.binary J).trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ 2 by norm_num) he)
  rw [Real.rpow_natCast] at h
  have hu : J.card ≤ 2^m := by exact_mod_cast h
  exact a.size.not_ge hu

theorem Failure.separated (a : Failure W w f T J m) : Separated w f J := by
  intro i hi j hj hne
  by_contra! h
  obtain ⟨P,Q,hp,hq,h₁,h₂,he,ha,hb⟩ := a.fam.unit_split hi hj hne h
  have h₃ := a.prior (by decide : 0 < 1) hp.1 h₁ (by simpa using ha)
  have h₄ := a.prior (by decide : 0 < 1) hq.1 h₂ (by simpa using hb)
  have h₅ : 2*P.card < J.card := by simpa using h₃
  have h₆ : 2*Q.card < J.card := by simpa using h₄
  omega

theorem Family.count_restriction (a : Family W w f T) (hw : ∀ v, 0 < w v)
    (hr : ranked H W r) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i)) (J : Finset I) :
    J.card ≤ index r (left W w f T J) := by
  let D := core W f J
  let g (i : ↥J) := f i.val \ D
  have hd (i : ↥J) : D ⊆ f i.val := core_in i.property
  have hi : Injective g := by
    intro i j he
    apply Subtype.ext
    apply a.inj
    exact (sdiff_union_of_subset (hd i)).symm.trans
      ((congrArg (· ∪ D) he).trans (sdiff_union_of_subset (hd j)))
  have hp (i : ↥J) : Pure (outside H D) (W \ D) w (left W w f T J) (g i) := by
    refine ⟨sdiff_subset_sdiff (ho i.val).1 Subset.rfl,?_,touches.mpr ?_⟩
    · unfold g
      rw [sum_sdiff_eq_sub (hd i),(ho i.val).2.1]
      rfl
    intro E hE
    obtain ⟨he,hh⟩ := mem_filter.mp hE
    obtain ⟨v,hv,hf⟩ := touches.mp (ho i.val).2.2 E he
    exact ⟨v,hv,mem_sdiff.mpr ⟨hf,disjoint_left.mp hh hv⟩⟩
  let e := J.equivFin.symm
  exact contains hw (outside_rank hr D) (outside_budget hw hc D)
    (hi.comp e.injective) (fun i => hp (e i))

theorem Failure.graph_sub (a : Failure W w f T J m) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i)) :
    J.card ≤ index 2 (left W w f T J) :=
  a.fam.count_restriction hw hr hc ho J

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
