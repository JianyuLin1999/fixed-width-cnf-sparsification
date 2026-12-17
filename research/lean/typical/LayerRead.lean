import Pruned

/-!
# Reading a sound family on one upper layer

The decision map is fixed before drawing the host. The statement is
uniform in all subgraphs of the sampled host, regardless of their origin.
-/
namespace Typical.Packing
open Finset Face Signal Escape Moments Extensions Induced Filter
open scoped Classical Topology
noncomputable section
variable {n k m : ℕ} {d x f A B C β γ η z ε : ℝ}

def sizeAt (k : ℕ) (γ : ℝ) (n : ℕ) := anchor k k γ n

def ReadsLayer (k : ℕ) (γ A d ε z : ℝ) : Prop :=
  ∃ R : ∀ n, Graph n k → Graph n k, WHP k fun n H => ∀ D ⊆ H,
    3*threshold k A n (sizeAt k γ n) ≤ ((layer (sizeAt k γ n) D).card:ℝ) →
      decodes (R n) (quota d ε (n.choose k)) (allowance z (n.choose k)) D H

theorem sizes (hk : 2 ≤ k) (hg : 1 < γ) (hg' : γ ≤ 2) (hb : β < 1) :
    ∀ᶠ n in atTop, k ≤ sizeAt k γ n ∧ cutoff k β n ≤ sizeAt k γ n ∧
      sizeAt k γ n ≤ cutoff k γ n ∧ (sizeAt k γ n:ℝ) ≤ 2*scale k n := by
  filter_upwards [anchor_lower hk (by omega : 0 < k) hg,
    (scale_top hk).eventually_ge_atTop (k:ℝ)] with n ha hr
  rw [one_mul] at ha
  have hs : 0 ≤ scale k n := (Nat.cast_nonneg k).trans hr
  refine ⟨Nat.cast_le.mp (hr.trans ha),?_,anchor_le _ _ _ _,
    cap_size (by linarith) hg' hs (anchor_le _ _ _ _)⟩
  by_cases hp : 0 ≤ β
  · apply Nat.cast_le (α:=ℝ) |>.mp
    exact (Nat.floor_le (mul_nonneg hp hs)).trans
      ((mul_le_of_le_one_left hs hb.le).trans ha)
  simp [cutoff,Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hs)]

theorem small_region (hk : 2 ≤ k) (hg : 1 < γ) (hg' : γ ≤ 2)
    (hC : 0 < C) (hA : A < C*γ) (h : Room k (A+η))
    (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hx : Real.exp (f*x)*(d+Real.exp (-f)) ≤ Real.exp (-C*k)) (m : ℕ) :
    WHP k (fun n H => Uniform (sizeAt k γ n) m x d (threshold k A n (sizeAt k γ n))
      (cap k η n (sizeAt k γ n)) H) := by
  apply uniform_whp
  filter_upwards [limit_budget hk h m, sizes hk hg hg' zero_lt_one,
    few_local hk hC hA hf hd hx,eventually_gt_atTop (0:ℕ)] with n hl hs hf' hn
  exact ⟨mul_pos (price_pos _ _) (ideal_pos hn _ _ _),
    (mul_pos (Real.exp_pos _) (ideal_pos hn _ _ _)).le,hl _ hs.1 hs.2.2.2,hf'⟩

theorem read_layer (hk : 2 ≤ k) (hg : 1 < γ) (hg' : γ ≤ 2) (hgk : γ^(k-1) < k)
    (hA : 0 < A) (h : Room k A) (hC : A < C*γ)
    (hz : 0 < z) (hd : d-ε/4 < Real.exp (-C*k)) : ReadsLayer k γ A d ε z := by
  have hk' : 0 < k := by omega
  have hC' : 0 < C := pos_of_mul_pos_left (hA.trans hC) (by linarith : 0 ≤ γ)
  obtain ⟨β,hb,hb',hsec⟩ := choose_prefix hk' (by linarith : 0 < γ) hgk
  obtain ⟨f,u,hf,hu,_,hx⟩ := choose_inside k (max_lt (Real.exp_pos _) hd)
  obtain ⟨η,hη,hroom⟩ := h.slack
  obtain ⟨θ,ht,ht',he⟩ := escape_window hk hb hb' hg hg' hsec hz hu hA
  have hl := small_region hk hg hg' hC' hC hroom hf.le (le_max_left _ _) hx ⌊1/θ⌋₊
  have hp := prune_whp hk hb hb' hg hg' hsec hη A
  have hh := balanced hk' ⌊1/θ⌋₊ ht
  refine ⟨fun _ => region (tint z) θ,?_⟩
  apply WHP.mono ((he.and hl).and (hp.and hh))
  filter_upwards [sizes hk hg hg' hb',eventually_ge_atTop k] with n hs hn H hH D hD hbig
  refine ⟨hD,Nat.ceil_le.mpr ?_,accurate hn ht ht' hH.2.2 hD⟩
  by_contra! hsmall
  have hc := hsmall.le.trans (mul_le_mul_of_nonneg_right
    (le_max_right (0:ℝ) (d-ε/4)) (Nat.cast_nonneg (n.choose k) (α:=ℝ)))
  have hcap : 0 ≤ cap k η n (sizeAt k γ n) :=
    (mul_pos (Real.exp_pos _) (ideal_pos (hk'.trans_le hn) _ _ _)).le
  exact hbig.not_gt (region_count hs.1 hcap hH.1.2 hD
    (region_small D hn (tint_pos _).le ht) hc
    (hH.1.1 D hD _ hs.2.1 hs.2.2.1) (hH.2.1 _ hs.1 hs.2.2.1))

end
end Typical.Packing
