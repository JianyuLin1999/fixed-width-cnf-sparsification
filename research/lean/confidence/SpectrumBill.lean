import SpectrumIncrement
import SpectrumTransversals
import SpectrumRestore

/-!
# The product of effective costs covers the full price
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

theorem product_bill [Fintype I] [Nonempty I] {f : I → Finset V} {J : I → Graph V}
    {u : I → ℝ} (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T)
    (ht : 7/8 ≤ T) (hf : ∀ i, f i ⊆ W) (hh : ∀ i, Hits (J i) (outside H (f i)))
    (he : ∀ i, u i = mass w (f i) + 4*Fragments.price w (J i))
    (hu : ∀ i, u i ≤ 1) (hR : (∑ i, Fragments.price w (J i)) ≤ 1/8)
    (hd : mass w (twice W f univ) ≤ 1/4) : T ≤ ∏ i, u i := by
  let D := twice W f univ
  let v (i : I) := mass w (f i \ D)
  let R := ∑ i, Fragments.price w (J i)
  have h₀ : 0 ≤ R := sum_nonneg fun i _ => nn hw _
  have h₁ (i) : u i - v i = mass w (f i ∩ D) + 4 * Fragments.price w (J i) := by
    unfold v
    linarith only [he i,mass_split (f i) D w]
  have h₂ (i) : v i ≤ u i := by linarith only [h₁ i,mass_nn hw (f i ∩ D),nn hw (J i)]
  have h₃ := product_gain univ (u:=u) (v:=v) (fun _ => mass_nn hw _) h₂ hu
  have h₄ : 2 * mass w D + 4*R ≤ ∑ i, (u i - v i) := by
    simp_rw [h₁]
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add (twice_mass hw W f) le_rfl
  obtain ⟨K,_,hK,hK'⟩ := common_graph hw hr hc hh
  have hp : T - R ≤ mass w D + ∏ i, v i := purchase_product hw hK hf hK'
  have hp' : 1/2 ≤ ∏ i, v i := by
    change R ≤ 1/8 at hR
    change mass w D ≤ 1/4 at hd
    linarith only [hp,hR,hd,ht]
  have hx := mul_le_mul hp' h₄
    (show 0 ≤ 2 * mass w D + 4*R by linarith only [mass_nn hw D,h₀]) (by linarith)
  linarith only [hx,hp,h₀,h₃]

end
end Flagship.Containers.Routing.Precision.Spectrum
