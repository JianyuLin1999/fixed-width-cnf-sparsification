import TileLimits

/-!
# The sharp upper coefficient for typical bounded-width existential CNF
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

theorem deploy (hk : 2 ≤ k) (hp : 0 < p) (ho : p < 1) (hL : 0 < L)
    (hP : 0 ≤ P) (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < η) (hh : t*P ≤ η/2)
    (hf : Finish (Fin k) (start p hp ho) L δ β P)
    (hs : FitsScale k η β δ γ t L)
    (hn : 1 ≤ n) (hg : exp L ≤ (n:ℝ)^(k-1)) (hb : (n:ℝ)*exp L ≤ b) :
    ((bitLaw p hp ho).iid _).Pr (fun x : Edge n k → Bool => ¬Success b (k*L) (P+2*η) x) ≤
      exp (-((n.choose k:ℝ)/exp (γ*L))) := by
  obtain ⟨U,X,fu,du,hu,fx,M,hm,hc,hd,ha⟩ := hf
  obtain ⟨R,hR,hv⟩ := M.fixed hm hp ho
  let d := n / Fintype.card U
  have hd' : d * Fintype.card U ≤ n := Nat.div_mul_le_self _ _
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin d × U) (β:=Fin n)
    (by simpa using hd')
  obtain ⟨h₁,h₂,h₃⟩ := hs n b d hn hg hb U f R hd'
    (Nat.lt_div_mul_add Fintype.card_pos) hd (hR.symm ▸ ha)
  rw [Fintype.card_fin] at hc
  apply le_trans (finite_upper f R hk _ (hv.trans hc) hP (by positivity) he ht ht' hh h₁ h₂)
  rw [exp_le_exp,neg_div]
  exact neg_le_neg h₃

theorem entropy_upper (hk : 2 ≤ k) (hp : 0 < p) (ho : p < 1) (he : 0 < ε) (hg : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ n b : ℕ, 1 ≤ n → exp L ≤ (n:ℝ)^(k-1) → (n:ℝ)*exp L ≤ b →
    ((bitLaw p hp ho).iid _).Pr
      (fun x : Edge n k → Bool => ¬Success b (k*L) (entropy p+ε) x) ≤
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
  filter_upwards [hs,hf δ hδ,eventually_gt_atTop (0:ℝ)] with L hs hf hl
  intro n b hn hg hb
  rw [show entropy p + ε = P + 2*(ε/4) by unfold P;ring]
  exact deploy hk hp ho hl hP.le ht hu.1.le (by positivity) hu.2.le hf hs hn hg hb

end
end Typical.Boxes
