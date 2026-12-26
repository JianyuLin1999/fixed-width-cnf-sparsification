import SplitFifthBase
import SplitFifthUpper

/-!
# The floor bound for nonnegative multiples of one fifth
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

variable {A : ℝ}

theorem Family.fifth_initial (h : Family W w f T) (g : OnGrid w 5)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W)
    (hm : m < 3) (slot : FifthLine m t A) :
    Level W w f T J m t A := by
  intro hu
  cases slot with
  | integer he =>
    rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
    · have hc := h.cut_base hs (by push_cast at hu;linarith)
      exact fifth_single hc le_rfl le_rfl
    have hc := h.fifth_two g hs hf (by push_cast at hu;linarith)
    exact (show (J.card:ℝ) ≤ 2 by exact_mod_cast hc).trans (by norm_num)
  | lower he =>
    have hm' : m = 2 := by omega
    subst m
    have hc := h.fifth_three g hs hf (by push_cast at hu;exact hu)
    exact (show (J.card:ℝ) ≤ 3 by exact_mod_cast hc).trans (by norm_num)
  | middle he => omega
  | upper =>
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl|rfl|rfl
    · have hc := h.cut_base hs (by push_cast at hu;linarith)
      exact (show (J.card:ℝ) ≤ 1 by exact_mod_cast hc).trans (by norm_num)
    · have hc := h.grid_two (J:=J) (by push_cast at hu;linarith)
      exact (show (J.card:ℝ) ≤ 2 by exact_mod_cast hc).trans (by norm_num)
    have hc := h.fifth_four g hs hf (by push_cast at hu;exact hu)
    exact (show (J.card:ℝ) ≤ 4 by exact_mod_cast hc).trans (by norm_num)

/-- All four lines are propagated together through every proper subfamily. -/
theorem Family.fifth_levels (h : Family W w f T) (g : OnGrid w 5)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W)
    (slot : FifthLine m t A) : Level W w f T J m t A := by
  induction J using Finset.strongInductionOn generalizing m t A with
  | _ J ih =>
    have prior : FifthPrior W w f T J :=
      fun R hr _ _ _ hh => ih R hr (hs.sub hr.1) (fun i hi => hf _ (hr.1 hi)) hh
    rcases lt_or_ge m 3 with hm|hm
    · exact h.fifth_initial g hs hf hm slot
    cases slot with
    | integer _ => exact h.fifth_integer g prior hm
    | lower _ => exact h.fifth_lower g prior hm
    | middle _ => exact h.fifth_middle g hs hf prior hm
    | upper => exact h.fifth_upper g prior hm

theorem Family.fifth_left (h : Family W w f T) (g : OnGrid w 5) (J : Finset I)
    (hf : ∀ i ∈ J, f i ⊆ W) (hu : left W w f T J ≤ m+4/5) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  induction J using Finset.strongInductionOn generalizing m with
  | _ J ih =>
    by_cases hs : Separated w f J
    · simpa only [mul_one] using h.fifth_levels g hs hf (.upper (m:=m)) hu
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

theorem Family.fifth (h : Family W w f T) (g : OnGrid w 5)
    (ht : T < m+1) (J : Finset I) : J.card ≤ 2^m := by
  let U := W ∪ J.biUnion f
  have hw (i : I) : mass w (f i) ≤ m+4/5 := by
    have hl := g.round (by decide) ((h.weight i).trans_lt ht)
    push_cast at hl
    linarith
  have hh : Family W w f (m+4/5) := ⟨h.pos,h.inj,hw,h.unit⟩
  have he := hh.enlarge_ground (show W ⊆ U from subset_union_left)
  have hf : ∀ i ∈ J, f i ⊆ U :=
    fun i hi _ hv => mem_union_right _ (mem_biUnion.mpr ⟨_,hi,hv⟩)
  have hd : left U w f (m+4/5) J ≤ m+4/5 :=
    sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  exact_mod_cast he.fifth_left g J hf hd

theorem DominatingIndependent.five {R : V → V → Prop} {d : ℕ} {F : Finset (Finset V)}
    (h : DominatingIndependent W R 5 d F) : F.card ≤ 2^(d/5) := by
  simpa using (h.family (by decide)).fifth (reciprocal_grid V (by decide : 0 < 5))
    (quotient_level (by decide) d) univ

theorem gridTest_five : gridTest 5 := by
  apply (gridTest_iff_assertion (by decide : 0 < 5)).mpr
  intro V I inst W w f T m h g ht J
  exact h.fifth g ht J

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
