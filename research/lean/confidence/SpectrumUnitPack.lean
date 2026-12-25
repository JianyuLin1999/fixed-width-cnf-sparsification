import SpectrumCollision
import SpectrumMargin
import SpectrumRestore

/-!
# At most r near-optimal cores close to price one
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem Margin.exclude (hd : Margin r δ) (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hl : 1-δ ≤ T) (hu : T ≤ 1+δ) :
    ¬ Pack H W w T δ (r+1) := by
  rintro ⟨f,hf,hs⟩
  have h₁ := hd.shared hw (Fintype.card_fin (r+1)).le W (f:=f)
    (fun i j hij => collision hw hc hd.small hl hu (hf i) (hf j) (hs i j hij))
  choose J hh hp using fun i => (hf i).2.2.2
  obtain ⟨K,hk,hc',ht⟩ := common_graph hw hr hc hh
  have h₂ : Hits (singles (twice W f univ)) K := by
    refine touches.mpr ?_
    intro E he
    choose z hz hg using fun i => touches.mp (ht i) E he
    have h₀ : Fintype.card ↥E < Fintype.card (Fin (r+1)) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact Nat.lt_succ_of_le (hk E he).2.2
    obtain ⟨i,j,hij,hij'⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => (⟨z i,hz i⟩ : E)) h₀
    have heq : z i = z j := congrArg Subtype.val hij'
    exact ⟨z i,hz i,twice_of ((hf i).1 (hg i)) (mem_univ i) (mem_univ j)
      hij (hg i) (heq.symm ▸ hg j)⟩
  have h₃ := (hc' _ h₂).trans_eq (sites_price _ _)
  have h₄ := sum_le_sum (s:=univ) (fun i _ => hp i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₄
  unfold mass at h₁
  linarith only [h₁,h₃,h₄,hl,hd.small,hd.linear (Nat.le_refl (r+1))]

end
end Flagship.Containers.Routing.Precision.Spectrum
