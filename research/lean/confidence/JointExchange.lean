import JointChain
import JointPaid

/-!
# Private witnesses in the symmetric difference of two covers
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

/-- A path is relevant only inside an exchange of two covers. -/
def exchangeFree (H : Graph V) (w : V → ℝ) (F G : Finset V) : Prop :=
  LightPathFree H ((F \ G) ∪ (G \ F)) w

theorem LightPathFree.exchange (h : LightPathFree H W w) (h₁ : F ⊆ W) (h₂ : E ⊆ W) :
    exchangeFree H w F E := by
  have hs : (F \ E) ∪ (E \ F) ⊆ W :=
    union_subset (sdiff_subset.trans h₁) (sdiff_subset.trans h₂)
  exact fun a ha b hb c hc d hd e he => h a (hs ha) b (hs hb) c (hs hc) d (hs hd) e (hs he)

private theorem exchange_touch (ho : ∀ i, Pure H W w T (f i))
    (hv : v₀ ∉ f i) (he : ({v₀,u₀} : Finset V) ∈ H) : u₀ ∈ f i := by
  obtain ⟨x,hx,hf⟩ := touches.mp (ho i).2.2 _ he
  rcases mem_insert.mp hx with rfl|h
  · exact False.elim (hv hf)
  exact (mem_singleton.mp h) ▸ hf

theorem exchangeFree.private_row (h : exchangeFree H w (f i) (f j))
    (ho : ∀ i, Pure H W w T (f i))
    (ha : A ⊆ f i \ f j) (hu : ∀ v ∈ U, v ∉ f i)
    (hv : v₀ ∈ U) (hj : v₀ ∈ f j)
    (he : (adj H A v₀).Nonempty) (hl : ∀ x ∈ adj H A v₀, w x < 1) :
    ∃ x ∈ A, v₀ ∈ adj H U x ∧ ∃ p ∈ adj H U x,
      ∀ y ∈ A, ({y,p} : Finset V) ∈ H → adj H U y = adj H U x := by
  let R := U ∩ f j
  have sub (x) (hx : x ∈ A) : adj H R x = adj H U x := by
    ext y
    rw [adj_mem,adj_mem,show R = U ∩ f j from rfl,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,exchange_touch ho
      (mem_sdiff.mp (ha hx)).2 h.2⟩,h.2⟩⟩
  have hr : R ⊆ f j \ f i := fun v hv =>
    mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hu v (mem_inter.mp hv).1⟩
  have hd : Disjoint R A := disjoint_left.mpr fun _ hy hx =>
    (mem_sdiff.mp (ha hx)).2 (mem_sdiff.mp (hr hy)).1
  unfold exchangeFree at h
  obtain ⟨x,hx,p,hp,hw⟩ := h.witness (hr.trans subset_union_right) (ha.trans subset_union_left)
    hd (fun _ hu _ hv he => (mem_sdiff.mp (hr hv)).2 (exchange_touch ho (mem_sdiff.mp (hr hu)).2 he))
    (fun _ hu _ hv he => (mem_sdiff.mp (ha hv)).2 (exchange_touch ho (mem_sdiff.mp (ha hu)).2 he))
    (mem_inter.mpr ⟨hv,hj⟩) he hl
  obtain ⟨hx,hx'⟩ := adj_mem.mp hx
  refine ⟨x,hx,adj_mem.mpr ⟨hv,by rwa [pair_comm]⟩,p,?_,fun y hy he => ?_⟩
  · rwa [←sub x hx]
  rw [←sub x hx,←sub y hy]
  exact hw y (adj_mem.mpr ⟨hy,by rwa [pair_comm]⟩)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
