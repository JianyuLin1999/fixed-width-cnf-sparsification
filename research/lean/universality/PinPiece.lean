import PinClose

/-!
# A bounded piece containing the required neighbourhood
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

def roomFor (K Δ L : ℕ) (a ρ : ℝ) :=
  0 ≤ a ∧ a*ρ < 1 ∧ (1+ρ)*(2*(Δ:ℝ)+1)^(L+L+1) ≤ (1-a*ρ)*K

theorem piece (hr : 0 < ρ) (hk : roomFor K Δ L a ρ)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (ho : One J ρ) (o : Fin m) :
    ∃ A, reach J o (L+L+1) ⊆ A ∧ guarded J A a ∧ (1+ρ)*A.card ≤ K := by
  obtain ⟨ha,hg,hb⟩ := hk
  obtain ⟨A,hs,hc,ht⟩ := enclose J ha (reach J o (L+L+1))
  refine ⟨A,hs,hc,?_⟩
  have hh := one_small ho hr (Subset.refl A) (inner_sub J A) (inner_on J A)
  have he : ((reach J o (L+L+1)).card:ℝ) ≤ (2*(Δ:ℝ)+1)^(L+L+1) := by
    exact_mod_cast reach_card hj hd o (L+L+1)
  have hx : (1-a*ρ)*A.card ≤ (2*(Δ:ℝ)+1)^(L+L+1) := by
    unfold energy at ht
    linarith [mul_le_mul_of_nonneg_left hh ha]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hg)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans hb

theorem to_host (hm : m ≤ n) (ho : o ∈ A₀) :
    ∃ (W : Finset (Fin n)) (e : Fin n → Fin m) (u : Fin n),
      Set.InjOn e W ∧ W.image e = A₀ ∧ u ∈ W ∧ e u = o := by
  have : Nonempty (Fin m) := ⟨o⟩
  let f := Fin.castLE hm
  obtain ⟨e,he⟩ := (Fin.castLE_injective hm).hasLeftInverse
  refine ⟨A₀.image f,e,f o,?_,?_,mem_image_of_mem f ho,he _⟩
  · intro x hx y hy hxy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    rw [he u,he v] at hxy
    exact congrArg f hxy
  rw [image_image,show e ∘ f = id from funext he,image_id]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
