import PinPiece
import OneDensity

/-!
# Realizing the bounded piece as a template on ambient labels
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

structure Model (J : Host m) (W : Finset (Fin n)) (e : Fin n → Fin m) (o : Fin n)
    (K L : ℕ) (a ρ : ℝ) : Prop where
  inject : Set.InjOn e W
  root : o ∈ W
  ball : reach J (e o) (L+L+1) ⊆ W.image e
  closed : guarded J (W.image e) a
  size : (1+ρ)*W.card ≤ K

theorem model_exists (hm : m ≤ n) (hm' : 0 < m)
    (hr : 0 < ρ) (hk : roomFor K Δ L a ρ)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (ho : One J ρ) :
    ∃ (W : Finset (Fin n)) (e : Fin n → Fin m) (o : Fin n), Model J W e o K L a ρ := by
  let o : Fin m := ⟨0,hm'⟩
  obtain ⟨A,hb,hg,hc⟩ := piece hr hk hj hd ho o
  obtain ⟨W,e,u,hi,he,hu,ho⟩ := to_host hm (hb (self_reach ..))
  refine ⟨W,e,u,hi,hu,by rwa [he,ho],by rwa [he],?_⟩
  rwa [←he,card_image_of_injOn hi] at hc

theorem Model.shape (h : Model J W e o₀ K L a ρ) (hr : 0 < ρ) (ho : One J ρ) (x : ℝ) :
    goodShape W (pull W J e) K (factor x n) (strength ρ x n) := by
  have hn := Nat.zero_lt_of_lt o₀.isLt
  obtain ⟨hh,hw,_⟩ := pull_props (show pull W J e ⊆ pull W J e from Subset.rfl)
  have hf := pull_one h.inject Subset.rfl ho
  have hl := one_small hf hr (Subset.refl W) Subset.rfl hw
  have hx := h.size
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp ?_,Nat.cast_le (α:=ℝ) |>.mp ?_,hw,hh,
    one_sufficient hn hr hf x⟩
  · linarith [mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) W.card)]
  linarith [Nat.cast_nonneg (α:=ℝ) W.card]

theorem Model.inward (h : Model J W e o₀ K L a ρ)
    (hx : v ∈ reach (pull W J e) o₀ (L+L)) :
    stepSet J (e v) ⊆ W.image e := by
  intro y hy
  have he := (pull_props (show pull W J e ⊆ pull W J e from Subset.rfl)).2.2
  apply h.ball
  rw [reach]
  exact mem_biUnion.mpr ⟨_,he.ball hx,hy⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
