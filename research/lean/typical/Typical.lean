import Probes

/-!
# Uniform random k-graphs and the typical dictionary lower bound

This module isolates the random-graph input from the deterministic probe
and coding argument. The two rate parameters τ and π control recall and
precision respectively. All statistics below count original assignments.
-/

namespace Typical
open Finset Filter
open scoped Classical Topology
noncomputable section

abbrev Point (n : ℕ) := Finset (Fin n)
abbrev Edge (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)
abbrev Graph (n k : ℕ) := Finset (Edge n k)
abbrev Dictionary (n : ℕ) := Finset (Finset (Point n))

variable {n k : ℕ}

theorem edge_count (n k : ℕ) : Fintype.card (Edge n k) = n.choose k := by
  simp [Edge]

/-- The host edges are exactly the absent positive clauses. -/
def edges (n k : ℕ) (x : Point n) : Graph n k :=
  univ.filter fun z => z.val ⊆ x

theorem edges_card (n k : ℕ) (x : Point n) : (edges n k x).card = x.card.choose k := by
  let f : Edge n k → Point n := Subtype.val
  have he : (edges n k x).image f = x.powersetCard k := by
    ext z
    rw [mem_image, mem_powersetCard]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(mem_filter.mp ht).2, (mem_powersetCard.mp t.property).2⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨z,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,
        mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
  rw [← card_image_of_injective _ (show Function.Injective f from Subtype.val_injective),
    he, card_powersetCard]

theorem clique_iff (H : Graph n k) (x : Point n) :
    x ∈ solutions (edges n k) H ↔ ∀ z : Edge n k, z.val ⊆ x → z ∈ H := by
  rw [solutions, mem_filter, and_iff_right (mem_univ _)]
  exact ⟨fun h z hz => h (mem_filter.mpr ⟨mem_univ _,hz⟩),
    fun h z hz => h z (mem_filter.mp hz).2⟩

theorem empty_clique (hk : 0 < k) (H : Graph n k) :
    (solutions (edges n k) H).Nonempty := by
  refine ⟨∅, (clique_iff _ _).mpr ?_⟩
  intro z hz
  have hc := (mem_powersetCard.mp z.property).2
  have h := card_le_card hz
  rw [card_empty] at h
  omega

def layer (p : ℕ) (H : Graph n k) : Finset (Point n) :=
  (solutions (edges n k) H).filter fun x => x.card = p

/-- The internal k-subsets present in D determine the near-clique test. -/
def near (ζ : ℝ) (H D : Graph n k) : Finset (Point n) :=
  (solutions (edges n k) H).filter fun x =>
    (misses (edges n k) D x : ℝ) ≤ ζ * (edges n k x).card

structure Parameters (n k : ℕ) where
  p : ℕ
  v : ℕ
  L : ℕ
  a : ℕ
  q : ℕ
  e : ℕ
  τ : ℝ
  π : ℝ
  ζ : ℝ
  ρ : ℝ
  z : ℝ
  region : Graph n k → Graph n k

namespace Parameters

/-- The three deterministic properties needed of a host. The parameter a
counts internal k-edges, so the small tail is a lower tail on clique size.
The implication involving layer p is the finite input from Section 3.3.
The region function is fixed independently of H. -/
structure Regular (s : Parameters n k) (H : Graph n k) : Prop where
  tail : 4 * (((solutions (edges n k) H).filter fun x =>
    (edges n k x).card < s.a).card : ℝ) ≤ s.τ * (solutions (edges n k) H).card
  transfer : ∀ D ⊆ H, s.τ * (solutions (edges n k) H).card ≤
    4 * ((near s.ζ H D).card : ℝ) → s.ρ * (layer s.p H).card ≤ ((layer s.p D).card : ℝ)
  reconstruction : ∀ D ⊆ H, s.ρ * (layer s.p H).card ≤ ((layer s.p D).card : ℝ) →
    s.q ≤ (s.region D).card ∧ ((H \ D) ∩ s.region D).card ≤ s.e

def atypical (s : Parameters n k) : Finset (Graph n k) :=
  univ.filter fun H => ¬ s.Regular H

theorem Regular.recovers {s : Parameters n k} {H : Graph n k}
    (h : s.Regular H) (hz : 0 ≤ s.ζ) (hl : (s.L : ℝ) ≤ s.ζ * s.a) :
    Recovers (edges n k) s.region s.τ s.L s.q s.e H := by
  intro D hd hc
  refine ⟨hd, h.reconstruction D hd (h.transfer D hd ?_)⟩
  let S := solutions (edges n k) H
  let bad := S.filter fun x => (edges n k x).card < s.a
  have hi : close (edges n k) D s.L S ⊆ bad ∪ near s.ζ H D := by
    intro x hx
    obtain ⟨hs, hm⟩ := mem_filter.mp hx
    by_cases ha : (edges n k x).card < s.a
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,ha⟩)
    · have hle := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_lt.mp ha) : (s.a : ℝ) ≤ _) hz
      exact mem_union_right _ (mem_filter.mpr ⟨hs,(Nat.cast_le.mpr hm).trans (hl.trans hle)⟩)
  have hsize : ((close (edges n k) D s.L S).card : ℝ) ≤
      bad.card + ((near s.ζ H D).card : ℝ) :=
    by exact_mod_cast (card_le_card hi).trans (card_union_le _ _)
  unfold bad S at hsize
  linarith [h.tail]

/-- The inequalities used at a finite n. The symbol ε is the proposed
saving in the number of dictionary bits per possible edge. -/
structure Valid (s : Parameters n k) (M : ℕ) (δ d ε : ℝ) : Prop where
  recall_nonneg : 0 ≤ s.τ
  precision : 0 < s.π
  pieces : (M : ℝ) * (s.τ + s.π * (1+δ)) < 1-δ
  sampling : 4 * n.choose k ≤ (s.v+1) * (s.L+1)
  tolerance : 0 ≤ s.ζ
  threshold : (s.L : ℝ) ≤ s.ζ * s.a
  feasible : s.q ≤ n.choose k
  revealed : (d - ε/4) * n.choose k ≤ s.q
  rate : 0 < s.z
  small : s.z ≤ 1/2
  errors : (s.e : ℝ) ≤ s.z * n.choose k
  entropyCost : entropy s.z ≤ ε/4
  conditioning : (2 : ℝ)^(-(ε/4 * n.choose k)) ≤ s.π^s.v

theorem finite_lower {s : Parameters n k} {M : ℕ} {δ d ε : ℝ}
    (hk : 0 < k) (hd : 0 ≤ δ) (h : s.Valid M δ d ε)
    (hscale : 8 ≤ ε * (n.choose k : ℝ))
    (D : Dictionary n) (hD : (D.card : ℝ) ≤ (2 : ℝ)^((d-ε) * n.choose k)) :
    prob (successes (edges n k) D M δ) ≤ prob s.atypical +
      (2 : ℝ)^(-(ε/8 * n.choose k)) := by
  have hsub : exceptional (edges n k) s.region s.τ s.L s.q s.e ⊆ s.atypical := by
    intro H hh
    exact mem_filter.mpr ⟨mem_univ _, fun hr =>
      (mem_filter.mp hh).2 (hr.recovers h.tolerance h.threshold)⟩
  have hcost := mul_le_mul_of_nonneg_right h.entropyCost
    (Nat.cast_nonneg (n.choose k) : (0 : ℝ) ≤ n.choose k)
  have hg := dictionary_gap (edges n k) s.region D h.recall_nonneg h.precision hd h.pieces
    (v := s.v) (L := s.L) (by rw [edge_count]; exact h.sampling)
    (empty_clique hk) (q := s.q) (by rw [edge_count]; exact h.feasible)
    h.rate h.small (e := s.e) (by rw [edge_count]; exact h.errors)
    hD h.conditioning (g := ε/8 * n.choose k)
    (by rw [edge_count]; linarith [h.revealed])
  exact hg.trans (add_le_add_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)) _)

end Parameters

theorem choose_linear (hk : 0 < k) (n : ℕ) : n + 1 ≤ n.choose k + k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : j ≤ n
    · rw [Nat.choose_succ_succ]
      have := Nat.choose_pos hn
      omega
    · omega

theorem choose_tendsto (hk : 0 < k) : Tendsto (fun n : ℕ => (n.choose k : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨u,hu⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (u+k)] with n hn
  have h : u ≤ n.choose k := by have := choose_linear hk n; omega
  exact hu.le.trans (by exact_mod_cast h)

theorem gap_tendsto (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (2 : ℝ)^(-(ε/8 * n.choose k))) atTop (𝓝 0) := by
  have hh := (choose_tendsto hk).const_mul_atTop (show 0 < ε/8 by positivity)
  have ht := hh.const_mul_atTop (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hg := (Real.tendsto_exp_atTop.comp ht).inv_tendsto_atTop
  apply hg.congr'
  filter_upwards with n
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
  rfl

/-- The asymptotic statement isolates the random-graph work in the
regularity hypothesis. Parameters and the decoders are fixed independently
of the dictionaries. The number of pieces may depend on n. -/
theorem typical_lower {α δ ε : ℝ} {M : ℕ → ℕ}
    (hk : 2 ≤ k) (hd : 0 ≤ δ) (hε : 0 < ε)
    (s : ∀ n, Parameters n k)
    (valid : ∀ᶠ n : ℕ in atTop, (s n).Valid (M n) δ (Real.exp (-(k : ℝ)*α)) ε)
    (regular : Tendsto (fun n => prob (s n).atypical) atTop (𝓝 0))
    (D : ∀ n, Dictionary n)
    (budget : ∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
      (2 : ℝ)^((Real.exp (-(k : ℝ)*α)-ε) * n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 0) := by
  have hkp : 0 < k := by omega
  have hu := regular.add (gap_tendsto hkp hε)
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with n
    unfold prob
    positivity
  · have ht := (choose_tendsto hkp).const_mul_atTop hε
    filter_upwards [valid, budget, ht.eventually (eventually_ge_atTop 8)] with n h hb hs
    exact Parameters.finite_lower hkp hd h hs (D n) hb

end
end Typical
