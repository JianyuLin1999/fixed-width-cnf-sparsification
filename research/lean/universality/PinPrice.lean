import PinComplete

/-!
# The deterministic price lemma with a prescribed vertex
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

def ready (J : Host m) (G G₀ : Host n) (K d b : ℕ) (a : ℝ) :=
  ∀ B : Finset (Fin n), B.card ≤ m →
    ∃ (X Z : Finset (Fin n)) (e : Fin n → Fin m) (r s : ℕ),
      Z.card + r = m ∧ Z.card ≤ K ∧ fits d b r s ∧ rich G d Z s ∧
      rich G d Z ((n-Z.card)%d) ∧ Patch J G₀ X Z e a ∧ Disjoint (Z \ X) B

theorem integral (hp : Controls n K d Δ D b ρ α η)
    (hn : 0 < n) (hm : m+t*d=n) (hm' : 2*m ≤ n)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (ho : One J ρ)
    (ha : ready J G G₀ K d b (α+4*η)) :
    Heavy (rate n (α+2*η)) m (rest (admitted G d J) G₀) := by
  intro Λ hΛ
  by_contra! hc
  obtain ⟨hl,h₁⟩ := cover_tests hΛ ho
  have hv := valid_sub hl Subset.rfl
  have hb := Nat.cast_le.mp ((exceptional_small (rate_pos hn _).le hv).trans hc.le)
  obtain ⟨X,Z,e,r,s,hZ,hz,hs,hu,hg,hP,he⟩ := ha _ hb
  obtain ⟨P,hp,hc,f,hi,hh⟩ := completion hp hm hm' hZ hz hs hu hg hj hd ho hP hl h₁ hc.le he
  obtain ⟨C,hC,hs⟩ := hΛ.1 _ (mem_image_of_mem (fun E => E \ G₀) (mem_admitted hp hc hi J))
  obtain ⟨_,hw,hr⟩ := pull_props (hs.trans sdiff_subset)
  exact hh _ hC hw hr

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
