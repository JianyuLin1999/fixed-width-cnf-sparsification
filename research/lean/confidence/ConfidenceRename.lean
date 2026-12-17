import ConfidenceBudget

/-!
# Transport of cover prices by embeddings
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}

def renamed (e : V ↪ ι) (H : Graph V) := H.image (Finset.map e)

omit [DecidableEq V] in
theorem rename_rank (hr : ranked H W k) (e : V ↪ ι) : ranked (renamed e H) (W.map e) k := by
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  exact ⟨map_nonempty.mpr (hr E he).1,map_subset_map.mpr (hr E he).2.1,
    by simpa using (hr E he).2.2⟩

omit [DecidableEq V] in
theorem rename_cost (hc : Costly H w T) (he : ∀ v, z₀ (e v) = w v)
    (hz : ∀ i, 0 < z₀ i) (hb : Based H W) :
    Costly (renamed e H) z₀ T := by
  intro A ha
  let C := W.powerset.filter (fun F => F.map e ∈ A)
  have hh : Hits C H := by
    constructor
    · intro E hE
      obtain ⟨F,hf,hs⟩ := ha.1 (E.map e) (mem_image_of_mem _ hE)
      obtain ⟨D,hd,rfl⟩ := subset_map_iff.mp hs
      exact ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (hd.trans (hb E hE).2),hf⟩,hd⟩
    exact fun F hf => map_nonempty.mp (ha.2 _ (mem_filter.mp hf).2)
  have h₁ : renamed e C ⊆ A := by
    intro F hf
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp hd).2
  have hi : Fragments.price z₀ (renamed e C) = Fragments.price w C := by
    rw [Fragments.price,renamed,sum_image (map_injective e).injOn]
    exact sum_congr rfl fun F _ => by simp only [prod_map,he]
  apply le_trans (hc C hh)
  rw [←hi]
  exact sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => prod_nonneg (fun v _ => (hz v).le))

omit [DecidableEq V] in
theorem rename_law (e : V ↪ ι) (he : ∀ v, z₀ (e v) = w v)
    (W : Finset V) (t : ℝ) (f : Finset ι → ℝ) :
    mean (W.map e) z₀ t f = mean W w t (fun X => f (X.map e)) := by
  have h : (W.map e).powerset = W.powerset.image (Finset.map e) := by
    ext F
    simp only [mem_powerset,subset_map_iff,mem_image]
    aesop
  rw [mean,mean,h,sum_image (map_injective e).injOn,sum_map]
  simp only [Profile.line,prod_map,he]

end
end Flagship.Containers.Routing.Precision
