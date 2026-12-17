import FactorLibrary

/-!
# Entropy-optimal covers using a single sparse book chosen in advance
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable {P : ℝ}

theorem static_sides (hk : 2 ≤ k) (hp : 0 < p) (ho : p < 1) (he : 0 < ε) (hg : 0 < γ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → exp L ≤ (n:ℝ)^(k-1) →
    ∃ B : Book (Fin n), (B.card:ℝ) ≤ n * exp (α*L) ∧ (incidence B:ℝ) ≤ n * exp (α*L) ∧
    ((bitLaw p hp ho).iid _).Pr
      (fun x : Edge n k → Bool => ¬Factors B (k*L) (entropy p+ε) x) ≤
      exp (-((n.choose k:ℝ)/exp (γ*L))) := by
  have h := efficient (J:=Fin k) (by simpa using (show 1 ≤ k by omega))
    (start p hp ho) (half_pos he)
  rw [initial_entropy] at h
  obtain ⟨β,hβ,hβ',hf⟩ := h
  obtain ⟨δ,hδ,h⟩ := exists_between
    (show (0:ℝ) < min (1-β) (min (1/k) (γ/k)) by
      exact lt_min (by linarith) (by positivity))
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)] at h
  let P := entropy p+ε/2
  have hv := (start p hp ho).ppos
  rw [initial_entropy] at hv
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨t,ht,hu⟩ := exists_between (show (0:ℝ) < min 1 (ε/4/2/P) by positivity)
  rw [lt_min_iff,lt_div_iff₀ hP] at hu
  have hs := fitted (k:=k) (by omega) (show 0 < ε/4 by positivity) ht hβ
    (by linarith [h.1] : β+δ < 1) ((lt_div_iff₀ (by positivity)).mpr h.2.1)
    (by linarith [h.2.2] : (k:ℝ)*δ < γ)
  obtain ⟨α,hα,hα'⟩ := exists_between (show β+δ < 1 by linarith [h.1])
  refine ⟨α,by linarith,hα',?_⟩
  filter_upwards [hs,hf δ hδ,eventually_gt_atTop (0:ℝ),dominate 0 hα 2] with L hs hf hl hαL
  intro n hn hg
  have hb : (n:ℝ)*exp L ≤ ↑(n^k:ℕ) := by
    apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.cast_pow]
  obtain ⟨U,X,fu,du,u0,fx,M,hm,hc,hd,ha⟩ := hf
  obtain ⟨R,hR,hv⟩ := M.fixed hm hp ho
  let d := n / Fintype.card U
  have hd' : d * Fintype.card U ≤ n := Nat.div_mul_le_self _ _
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin d × U) (β:=Fin n)
    (by simpa using hd')
  obtain ⟨_,h₂,h₃⟩ := hs n _ d hn hg hb U f R hd'
    (Nat.lt_div_mul_add Fintype.card_pos) hd (hR.symm ▸ ha)
  rw [Fintype.card_fin] at hc
  have hw := wire_bill R hd' (hR.symm ▸ ha) hd hβ.le hl.le
  simp only [pow_zero,mul_one] at hαL
  have hx := hw.trans (mul_le_mul_of_nonneg_left hαL (Nat.cast_nonneg _))
  obtain ⟨hh,hb'⟩ := master_bound f R
  refine ⟨masterBook f R,(Nat.cast_le.mpr hh).trans hx,(Nat.cast_le.mpr hb').trans hx,?_⟩
  rw [show entropy p + ε = P + 2*(ε/4) by unfold P;ring]
  apply le_trans (finite_factors f R _ (hv.trans hc) hP.le (by positivity) (by positivity)
    ht hu.1.le hu.2.le h₂)
  rw [exp_le_exp,neg_div]
  exact neg_le_neg h₃

end
end Typical.Boxes
