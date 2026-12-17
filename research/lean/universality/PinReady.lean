import PinSizes

/-!
# From the common template event to the deterministic price hypothesis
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

theorem prepare (ha : source G d v k) (hd : 0 < d) (hb : 2 ≤ b)
    (hm : m+t*d=n) (hm' : m ≤ k+1) (ht : 16*K*m ≤ n) (hp : 0 < m)
    (hr : 0 < ρ) (hk : roomFor K Δ L a ρ)
    (hj : J ⊆ pairs m) (hj' : Deg J Δ) (ho : One J ρ)
    (hx : (m:ℝ)*factor x n ≤ n)
    (hs : ∀ s ∈ range n, supply G d v K L s (factor x n) (strength ρ x n) G₀) :
    ready J G G₀ K d b a := by
  obtain ⟨W,e,o,hW⟩ := model_exists (by omega : m ≤ n) hp hr hk hj hj' ho
  have hg := hW.shape hr ho x
  have hj₀ := card_pos.mpr (show W.Nonempty from ⟨_,hW.root⟩)
  have hc : W.card ≤ m := by
    rw [←card_image_of_injOn hW.inject]
    simpa using card_le_card (subset_univ (W.image e))
  obtain ⟨s,h₁,h₂,h₃⟩ := usable ha hd hb hm hm' ht hj₀ hg.1
    (show W.card+(m-W.card)=m by omega)
  intro B hB
  have hh : B.card*factor x n ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by unfold factor;positivity)).trans hx
  obtain ⟨τ,hτ,hu,hh'⟩ := hs s h₁ _ _ _ hg hW.root h₃ B hh
  obtain ⟨hτ,hq⟩ := mem_filter.mp hτ
  have hi := (mem_filter.mp hτ).2.1
  obtain ⟨X,f,hP,he⟩ := hW.move hj hi hu hh'
  obtain ⟨_,h₄,h₅⟩ := mem_filter.mp hq
  refine ⟨X,W.image τ,f,m-W.card,s,?_,?_,h₂,h₄,?_,hP,he⟩
  · rw [card_image_of_injOn hi];omega
  · rw [card_image_of_injOn hi];exact hg.1
  rwa [card_image_of_injOn hi]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
