import HeavyNestUpper

/-!
# Exact reduction to the maximum number of light vertices in an edge
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {H G : Graph ℕ} {W S E Y A B C D : Finset ℕ} {w u : ℕ → ℝ}
variable {t T x : ℝ} {k r : ℕ}
variable {m d : ℕ}

def lightValues (r d : ℕ) (t T : ℝ) : Set ℝ :=
  {z | ∃ (W : Finset ℕ) (H : Graph ℕ) (w : ℕ → ℝ), ranked H W r ∧
    (∀ v, 0 < w v) ∧ (∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ d) ∧
    Costly H w T ∧ z = survive H W w t}

theorem light_value (hw : ∀ v, 0 < w v) (hu : T ≤ 1) (hH : ranked H W d)
    (hc : Costly H w T) (k : ℕ) (t : ℝ) :
    blend t k (survive H W w t) ∈ lightValues (k+d) d t T := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [Nat.zero_add]
    refine ⟨W,H,w,hH,hw,fun E he => (card_filter_le _ _).trans (hH E he).2.2,hc,?_⟩
    simp [blend,miss_zero]
  obtain ⟨A,hd,ha⟩ := fresh W k
  let u (v) := if v ∈ W then w v else 1
  have hp (v) : 0 < u v := by unfold u; split; exact hw v; exact one_pos
  have he (v) (hv : v ∈ W) : u v = w v := if_pos hv
  have hf (v) (hv : v ∈ A) : u v = 1 := if_neg (disjoint_right.mp hd hv)
  have hr : ranked {A} A k := by
    intro E hE
    rw [mem_singleton.mp hE]
    exact ⟨card_pos.mp (ha.symm ▸ h),Subset.rfl,ha.le⟩
  have hb := joined_rank hd hH hr
  rw [Nat.add_comm d] at hb
  refine ⟨W ∪ A,H ⊻ {A},u,hb,hp,?_,append_cost hp hu (cost_change hH.base hp he hc) hf,?_⟩
  · intro E hE
    obtain ⟨F,hF,D,hD,rfl⟩ := mem_sups.mp hE
    rw [sup_eq_union,mem_singleton.mp hD]
    refine le_trans (card_le_card ?_) (hH F hF).2.2
    intro v hv
    obtain ⟨hv,hl⟩ := mem_filter.mp hv
    exact (mem_union.mp hv).resolve_right fun hv => (hf v hv).not_lt hl
  have hh := occurs hd hH hr u t
  rw [law_change he,law_change hf,edge,ha] at hh
  unfold blend
  linarith only [hh]

/-- The reverse inequality is obtained by adjoining a common set of
`k` unit vertices to every edge of an arbitrary rank-`d` instance. -/
theorem light_spectrum (ht : 0 < t) (hT : 0 < T) (hu : T ≤ 1)
    (hd : 1 ≤ d) (k : ℕ) (strict : Bool) :
    IsLUB (lightValues (k+d) d t T) (blend t k (worst d T t strict)) := by
  constructor
  · rintro z ⟨W,H,w,hH,hw,hl,hc,rfl⟩
    exact light_bound ht hT hu hd hH hw hl hc strict
  intro b hb
  have hp : 0 < 1-miss t k := by
    rw [miss,sub_sub_cancel]
    exact pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))) _
  change blend t k (worst d T t strict) ≤ b
  rw [blend,←le_sub_iff_add_le',mul_comm,←le_div_iff₀ hp]
  apply dominate hd hT ht strict
  intro W H q hq hr hc
  rw [le_div_iff₀ hp,mul_comm,le_sub_iff_add_le']
  exact hb (light_value (fun _ => hq) hu hr hc k t)

theorem light_sup (ht : 0 < t) (hT : 0 < T) (hu : T ≤ 1)
    (hd : 1 ≤ d) (k : ℕ) (strict : Bool) :
    sSup (lightValues (k+d) d t T) =
      1 - (1-exp (-t))^k * (1-worst d T t strict) := by
  have hl := light_spectrum ht hT hu hd k strict
  rw [hl.csSup_eq hl.nonempty,blend,miss]
  ring

end
end Flagship.Containers.Routing.Precision.Heavy
