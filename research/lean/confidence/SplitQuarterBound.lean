import SplitQuarterUpper

/-!
# Combining three levels and allowing unit differences
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem Family.quarter_levels (h : Family W w f T) (g : OnGrid w 4) (J : Finset I)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W) :
    (∀ m, 1 ≤ m → Level W w f T J m 0 (11/16)) ∧
    (∀ m, 2 ≤ m → Level W w f T J m (1/4) (3/4)) ∧
    (∀ m : ℕ, left W w f T J ≤ m+3/4 → (J.card:ℝ) ≤ (2:ℝ)^m) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    have prior : QuarterPrior W w f T J := by
      refine ⟨?_,?_,?_⟩
      · intro R hr
        exact (ih _ hr (hs.sub hr.1) (fun i hi => hf i (hr.1 hi))).1
      · intro R hr
        exact (ih _ hr (hs.sub hr.1) (fun i hi => hf i (hr.1 hi))).2.1
      intro R hr _ m hu
      rw [mul_one]
      exact (ih _ hr (hs.sub hr.1) (fun i hi => hf i (hr.1 hi))).2.2 m hu
    exact ⟨fun _ hm => h.quarter_int g hs prior hm,fun _ hm =>
      h.quarter_low g hs hf prior hm,fun _ hu => h.quarter_upper g hs prior hu⟩

theorem Family.quarter_left (h : Family W w f T) (g : OnGrid w 4) (J : Finset I)
    (hf : ∀ i ∈ J, f i ⊆ W) (hu : left W w f T J ≤ m+3/4) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  induction J using Finset.strongInductionOn generalizing m with
  | _ J ih =>
    by_cases hs : Separated w f J
    · exact (h.quarter_levels g J hs hf).2.2 m hu
    unfold Separated at hs
    push Not at hs
    obtain ⟨i,hi,j,hj,hn,hl⟩ := hs
    obtain ⟨P,Q,hp,hq,h₁,_,he,ha,hb⟩ := h.unit_split hi hj hn hl
    cases m with
    | zero =>
      norm_num at hu
      linarith [h.remaining h₁]
    | succ m =>
      push_cast at hu
      have hpa := ih _ hp (m:=m) (fun i hi => hf i (hp.1 hi)) (by linarith)
      have hqb := ih _ hq (m:=m) (fun i hi => hf i (hq.1 hi)) (by linarith)
      rw [he,Nat.cast_add,pow_succ]
      linarith

theorem Family.enlarge_ground (h : Family W w f T) (hw : W ⊆ U) :
    Family U w f T := by
  refine ⟨h.pos,h.inj,h.weight,?_⟩
  intro J i hi v hv hn
  refine (h.unit J i hi v hv hn).trans (h.mono (sdiff_subset_sdiff ?_ Subset.rfl))
  intro u hu
  exact mem_core.mpr ⟨hw (mem_core.mp hu).1,(mem_core.mp hu).2⟩

theorem Family.quarter (h : Family W w f T) (g : OnGrid w 4) (hu : T < m+1)
    (J : Finset I) : J.card ≤ 2^m := by
  have hl (i : I) : mass w (f i) ≤ m+3/4 := by
    obtain ⟨n,hn⟩ := g.total (f i)
    norm_num at hn
    have ht : n < 4*m+4 := by
      exact_mod_cast (show (n:ℝ) < 4*m+4 by linarith [h.weight i])
    have he : (n:ℝ) ≤ 4*m+3 := by exact_mod_cast (show n ≤ 4*m+3 by omega)
    linarith
  let U := W ∪ J.biUnion f
  have hh : Family W w f (m+3/4) := ⟨h.pos,h.inj,hl,h.unit⟩
  have he := hh.enlarge_ground (show W ⊆ U from subset_union_left)
  have hf : ∀ i ∈ J, f i ⊆ U :=
    fun i hi _ hv => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hv⟩)
  have hd : left U w f (m+3/4) J ≤ m+3/4 :=
    sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  exact_mod_cast he.quarter_left g J hf (m:=m) hd

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
