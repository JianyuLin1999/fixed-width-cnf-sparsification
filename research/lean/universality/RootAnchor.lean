import RootPlace
import RootStock

/-!
# The inverse anchor map and the allowed missing edges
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

structure Anchors (H G : Host n) (X W : Finset (Fin n)) (e : Fin n → Fin n) (ω p : ℝ) : Prop where
  inj : Set.InjOn e W
  inside : ∀ E ⊆ W, E.image e ∈ H → E ∈ G
  cover : X ⊆ W
  inward : ∀ v ∈ X, stepSet H (e v) ⊆ W.image e
  closed : closedZone H ω p (W.image e)

theorem Placed.anchors (ht : Placed H G X U e ω p) (hn : 0 < n) :
    ∃ g : Fin n → Fin n, Anchors H G X (U.image e) g ω p := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g := invFunOn e U
  have hg : ∀ x ∈ U, g (e x) = x := fun _ h => ht.inj.leftInvOn_invFunOn h
  have hx (v) (hv : v ∈ U.image e) : g v ∈ U ∧ e (g v) = v := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [hg _ hu];exact ⟨hu,rfl⟩
  have he : (U.image e).image g = U := by
    rw [image_image, image_congr (f:=g ∘ e) (g:=id) (fun x hx => hg x hx),image_id]
  refine ⟨g,?_,?_,ht.cover,?_,by rw [he];exact ht.closed⟩
  · intro v hv u hu h
    exact (hx v hv).2.symm.trans ((congrArg e h).trans (hx u hu).2)
  · intro E hu hh
    refine ht.inside (mem_image.mpr ⟨E.image g,mem_filter.mpr
      ⟨hh,image_subset_iff.mpr fun v h => (hx v (hu h)).1⟩,?_⟩)
    rw [image_image,image_congr (f:=e ∘ g) (g:=id) (fun x h => (hx x (hu h)).2),image_id]
  intro v hv
  rw [he]
  have h := hx v (ht.cover hv)
  exact ht.inward _ h.1 (by rwa [h.2])

theorem ReadyPatches.pinned (hr : ReadyPatches H X Δ K L D M ω p)
    (hq : Set.PairwiseDisjoint (𝒯 : Set (Finset (Fin n))) id)
    (hg : ∀ T ∈ 𝒯, against T K L M c ω p G)
    (ht : ∀ T ∈ 𝒯, spacious T X K c) (hl : 𝒯.card = L) (hd : 4*L*K ≤ D) (hd' : 0 < D) :
    ∃ W, W.card ≤ X.card*K ∧ ∃ f, Anchors H G X W f ω p := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) hr.large
  obtain ⟨B,hb,hs,hx⟩ := hr.cover hq hg ht hl
  have he := hb.closed hn hr.rise.le hr.pos hr.rounds hr.input hr.density hd
  obtain ⟨f,hf⟩ := hb.place hd' hr.input hx he
  exact ⟨_,(card_image_le.trans hb.zones).trans (Nat.mul_le_mul_right _ hs),hf.anchors hn⟩

end
end Flagship.Containers.Routing.Universality.Pivot
