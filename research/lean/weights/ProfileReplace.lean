import ProfileJoin

/-!
# Replacing all blocks independently, without assuming independence inside a block
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}

theorem interchange (hd : Disjoint W U) (p : ℝ) (f : Finset V → ℝ) :
    law (W ∪ U) p f = law U p (fun Y => law W p (fun X => f (X ∪ Y))) := by
  have h := blocks hd.symm (fun _ => 1) p f
  simp only [constant_weight,mul_one,union_comm] at h
  simp only [union_comm]
  exact h

theorem replace_all (ha : Apart pool) (hb : Apart tags) (hp : 0 ≤ p) (ht : 0 ≤ T)
    (hw : ∀ v ∈ keys.biUnion tags, 0 < cost v)
    (hc : ∀ o ∈ keys, Coupled (pool o) (emit o) (tags o) cost p T)
    (hon : ∀ o ∈ keys, Once Outer (tags o)) (R : Finset J) :
    law (keys.biUnion pool) p (fun X => okay Outer (readout keys pool emit X ∪ R)) ≤
      mean (keys.biUnion tags) cost T (fun Z => okay Outer (Z ∪ R)) := by
  induction keys using Finset.induction_on generalizing R with
  | empty => simp [readout,law_const,mean,line]
  | @insert o keys ho ih =>
    have he := fresh ha ho
    have he' := fresh hb ho
    have hw' : ∀ v ∈ keys.biUnion tags, 0 < cost v := fun v hv =>
      hw v (by rw [biUnion_insert];exact mem_union_right _ hv)
    rw [biUnion_insert,biUnion_insert,interchange he,blocks he']
    calc
      _ ≤ law (keys.biUnion pool) p (fun Y =>
          mean (tags o) cost T (fun Z => okay Outer (Z ∪ (readout keys pool emit Y ∪ R)))) := by
        apply law_mono hp
        intro Y hy
        apply le_trans _ (local_compare (hon o (mem_insert_self ..)) (hc o (mem_insert_self ..)) _)
        exact (law_congr (fun X hx => by rw [join ha ho hx hy,union_assoc]) p).le
      _ ≤ _ := by
        rw [flip _ _ _ _ _ (fun Y Z => okay Outer (Z ∪ (readout keys pool emit Y ∪ R)))]
        apply monotone ht (fun v hv =>
          (hw v (subset_biUnion_of_mem tags (mem_insert_self ..) hv)).le)
        intro Z _
        have hh := ih hw' (fun i hi => hc i (mem_insert_of_mem hi))
          (fun i hi => hon i (mem_insert_of_mem hi)) (Z ∪ R)
        simp only [union_left_comm Z,union_assoc]
        simpa only [union_left_comm Z,union_assoc] using hh

end
end Flagship.Containers.Routing.Profile
