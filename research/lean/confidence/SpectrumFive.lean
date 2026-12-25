import SpectrumOpposite

/-!
# The price of five graph states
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

theorem Network.bound {x : Fin 5 → Fin 5 → ℝ} (h : Network x b) :
    (∑ i, ∑ j, x i j) ≤ 2*(1+4*b) := by
  by_cases hl : 1 ≤ b
  · have hs := sum_le_sum (s:=univ) fun i _ => h.degree i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  by_cases hd : ∀ i, (∑ j, x i j) ≤ 2*b
  · have hs := sum_le_sum (s:=univ) fun i _ => hd i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  let e := Equiv.swap (0 : Fin 5) i
  have h₀ : e 0 = i := Equiv.swap_apply_left _ _
  have h₁ := (h.rename e).heavy_zero (by rw [Equiv.sum_comp e,h₀]; exact hi)
  simp_rw [Equiv.sum_comp e] at h₁
  rwa [Equiv.sum_comp e (fun a => ∑ j, x a j)] at h₁

theorem States.network {f : Fin 5 → Finset V} (h : States H W w T f) :
    Network (share w f) (mass w (active f) - T - 1) := by
  refine ⟨share_symm w f,share_zero w f,?_,?_,?_⟩
  · exact fun _ _ hij => by linarith [h.edge hij]
  · exact fun i => by linarith [h.row i]
  exact fun _ _ _ hij hik hjk hp => by linarith [h.cross hij hik hjk hp]

theorem five_price (h : Feasible 2 T 5) : 3 ≤ T := by
  by_contra! ht
  obtain ⟨W,H,w,f,hw,hr,hc,hi,hp⟩ := one_system h
  have h₁ : States H W w T f := ⟨hw,hr,hc,hi,hp,ht⟩
  have h₂ := h₁.volume
  push_cast at h₂
  linarith [h₁.network.bound]

theorem at_most_four (hT : 0 ≤ T) (ht : T < 3) : index 2 T ≤ 4 := by
  by_contra! hn
  exact ht.not_ge (five_price ((criterion (by decide) hT (n:=4)).mp hn))

end
end Flagship.Containers.Routing.Precision.Spectrum
