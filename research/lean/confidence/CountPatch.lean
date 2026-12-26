import CountPatchEdges

/-!
# A quantitative bipartite repair for two disjoint omission rows
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {H : Graph V} {v₀ u : V}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

private theorem patch_side {a b x M : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hb : b ≤ x) (hx : 1 ≤ x) (hm : a*b-M ≤ a*(x-1)) :
    a*b-M + a*|1-b| ≤ 4*(x-1) + 2*(x-b) := by
  have he : |1-b| ≤ (x-1)+(x-b) := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [hm,mul_le_mul_of_nonneg_left he ha,
    mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hb)]

/-- Each side pays for its share of the missing cross edges and
its own term in the skew. The two rows need not cover all labels. -/
theorem Match.patch_four (p : Match f J P Q) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hx : extra W w f J P ≤ 2) (hy : extra W w f J Q ≤ 2) :
    offer H w (bloc W f J P) (bloc W f J Q) ≤
      4 * (extra W w f J P - 1 + (extra W w f J Q - 1) +
        (extra W w f J P - mass w (bloc W f J Q)) +
        (extra W w f J Q - mass w (bloc W f J P))) := by
  let A := bloc W f J P
  let B := bloc W f J Q
  let x := extra W w f J P
  let y := extra W w f J Q
  have hb : vol w B ≤ x := vol_mono hw (p.first.in_pool p.second p.apart)
  have ha : vol w A ≤ y := vol_mono hw (p.second.in_pool p.first p.apart.symm)
  have h₁ := patch_side (vol_nn hw A) (ha.trans hy) hb
    (p.first.graph_gain hw hr hc ho) (p.bloc_gap hw hr hc ho)
  have h₂ := patch_side (vol_nn hw B) (hb.trans hx) ha
    (p.second.graph_gain hw hr hc ho) (p.symm.bloc_gap hw hr hc ho)
  rw [links_symm H w B A] at h₂
  rw [offer,p.first.bloc_internal ho,p.second.bloc_internal ho,skew]
  change 0 + 0 + 2*(vol w A*vol w B - links H w A B) +
    (vol w A*|1-vol w B| + vol w B*|1-vol w A|) ≤
      4*(x-1+(y-1)+(x-vol w B)+(y-vol w A))
  linarith only [h₁,h₂,ha,hb]
end
end Flagship.Containers.Routing.Precision.Spectrum.Split
