import PinRemainder

/-!
# Two ranges of the remainder order
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

variable {τ : Fin n → Fin n}

structure Scheme (n k K L d Δ D b : ℕ) (ρ α η x y : ℝ) : Prop where
  ctrl : Controls n K d Δ D b ρ α η
  space : roomFor K Δ L (α+4*η) ρ
  half : x ≤ 1/2
  tiny : 16*(K:ℝ)*x ≤ 1
  deep : x * factor y n ≤ 1
  long : x*n ≤ (k:ℝ)+1
  base : n%d ≤ k+1
  grows : ((Δ+1:ℕ):ℝ) ≤ factor (η/6) n
  logs : 32*Universality.scale n ≤ factor (η/6) n ^ 2
  prob : rate n (α+η) ≤ 1
  linear : LinearReady n Δ ρ x (rate n (α+η))

theorem Scheme.bounds (h : Scheme n k K L d Δ D b ρ α η x y)
    (hm : (m:ℝ) ≤ x*n) :
    2*m ≤ n ∧ m ≤ k+1 ∧ 16*K*m ≤ n ∧ (m:ℝ)*factor y n ≤ n := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have h₁ : 2*(m:ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right h.half hn]
  have h₂ : (m:ℝ) ≤ (k:ℝ)+1 := hm.trans h.long
  have h₃ : 16*(K:ℝ)*m ≤ n := by
    linarith [mul_le_mul_of_nonneg_right h.tiny hn,
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 16*(K:ℝ))]
  refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,?_⟩
  linarith [mul_le_mul_of_nonneg_right h.deep hn,
    mul_le_mul_of_nonneg_right hm (by unfold factor;positivity : 0 ≤ factor y n)]

theorem per_order (hp : Scheme n k K L d Δ D b ρ α η x y)
    (ha : source G d v k) (hx : ¬d ∣ n)
    (hs : ∀ s ∈ range n, supply G d v K L s (factor y n) (strength ρ y n) G₀)
    (he : possible n d m) :
    (coin (pairs n) (rate n (α+η)) (fun Y => lossAt G d Δ ρ m (G₀ ∪ Y))) ≤
      room (Universality.scale n) := by
  obtain ⟨hu,t,hm⟩ := he
  rcases le_or_gt (m:ℝ) (x*n) with h|h
  · obtain ⟨hh,hk,ht,hx'⟩ := hp.bounds h
    refine short_loss hp.ctrl hu hm hh ?_ hp.grows hp.logs hp.prob
    exact fun _ hj hd ho => prepare ha hp.ctrl.size hp.ctrl.spacing hm hk ht hu
      hp.ctrl.density hp.space hj hd ho hx' hs
  obtain ⟨W,hW,hc⟩ := flexible ha hp.ctrl.size hx hp.base hm
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := hp.linear m h (by omega)
  refine le_trans ?_ (large_loss h₁ h₂ hu hW hc h₃ h₄ hp.prob)
  exact coin_mono (rate_pos (by omega) _).le hp.prob
    (fun _ _ => loss_anti G d Δ ρ m subset_union_right)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
