import QuadAverage

/-!
# The shared pool and its two exceptional parts
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K : Finset I} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

variable {b c L : ℝ}

def unmixed (W : Finset V) (f : I → Finset V) (J K P Q : Finset I) :=
  (pool W f J K).filter fun v => Disjoint P (omissions f J v) ∨ Disjoint Q (omissions f J v)

theorem Family.unmixed_lt (a : Family W w f T)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hx : extra W w f J P < 3/2)
    (hy : extra W w f J Q < 3/2) (hk : K = J \ (P ∪ Q)) (hl : K.Nonempty) :
    mass w (unmixed W f J K P Q) < 1 := by
  obtain ⟨i,hi⟩ := hl
  have ht := hi
  rw [hk] at ht
  obtain ⟨hiJ,hi'⟩ := mem_sdiff.mp ht
  let A (R : Finset I) := pool W f J R ∩ f i
  have h (R) (hr : RowAt f J R) (hx : extra W w f J R < 3/2) (hn : i ∉ R) :
      mass w (A R) < 1/2 := by
    have hm : 1 ≤ mass w (pool W f J R \ f i) := by
      rw [pool_charge hiJ]
      exact a.charge hr hiJ hn
    change mass w (pool W f J R) < 3/2 at hx
    have he : mass w (pool W f J R \ f i) + mass w (A R) = mass w (pool W f J R) := by
      have he := sum_sdiff (f:=w) (show A R ⊆ pool W f J R from inter_subset_left)
      rwa [show pool W f J R \ A R = pool W f J R \ f i from by ext; simp [A]] at he
    linarith only [he,hx,hm]
  have h₁ := h P hp hx (fun t => hi' (mem_union_left _ t))
  have h₂ := h Q hq hy (fun t => hi' (mem_union_right _ t))
  have hs : unmixed W f J K P Q ⊆ A P ∪ A Q := by
    intro v hv
    obtain ⟨hv,hd⟩ := mem_filter.mp hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    have h' (R : Finset I) (hr : R ⊆ J) (hd : Disjoint R (omissions f J v)) : v ∈ A R := by
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_core.mpr ⟨(mem_core.mp hv).1,?_⟩,hn⟩,
        core_in hi hv⟩
      intro j hj
      by_contra t
      exact disjoint_left.mp hd hj (mem_omissions.mpr ⟨hr hj,t⟩)
    exact mem_union.mpr (hd.imp (h' _ hp.sub.1) (h' _ hq.sub.1))
  have hu : mass w (A P ∪ A Q) + mass w (A P ∩ A Q) = mass w (A P) + mass w (A Q) :=
    sum_union_inter
  have hg : 0 ≤ mass w (A P ∩ A Q) := sum_nonneg fun v _ => a.pos v
  linarith only [hu,hg,h₁,h₂,a.mono hs]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
