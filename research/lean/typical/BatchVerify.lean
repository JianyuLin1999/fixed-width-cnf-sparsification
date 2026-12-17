import PortAudit

/-!
# A batch of exact width-w lookup tests with unique internal assignments
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}
namespace Banks
variable [Fintype V] [Fintype X] [Fintype Z] [Fintype I] (Bnk : Banks X Z V)
variable {a : I → Ω → X} {z : I → Ω → Z}
variable [Fintype E] [Fintype D] [Fintype W] [Fintype L] [LinearOrder Z] [Nonempty Z]

def fullPrice (inputs rows dirs ports bundles w d h c m : ℕ) :=
  ports*bundles + inputs + 4*(m + typedCost inputs rows dirs ports w d h c)

def hidden (inputs rows dirs ports w d h c m : ℕ) :=
  ports + (m + typedCost inputs rows dirs ports w d h c)

include Bnk in
theorem batch_cnf {S : Set (Bit (Assignment J))} (hs : Known S)
    (hpre : Computes (base variableBit) S m)
    {a : I → Assignment J → X} (ha : ∀ i, Named S (a i) c)
    (hj : Fintype.card I ≤ Fintype.card Z)
    (ρ : E → W → D) (hρ : Injective ρ)
    {b : I → Assignment J → E × W × L} (d : E × W × L)
    (hb : ∀ i j, Named S (fun ω => ρ (b i ω).1 j) c)
    (hc : ∀ i, Named S (fun ω => (b i ω).2.1) c)
    (hd : ∀ i, Named S (fun ω => (b i ω).2.2) c)
    (f : X → E × W × L → Bool) {y : I → Bit (Assignment J)} (hy : ∀ i, y i ∈ S)
    (hw : 3 ≤ Fintype.card W) :
    Encodes (fun ω => ∀ i, f (a i ω) (b i ω) = y i ω) (Fintype.card W)
      (fullPrice (Fintype.card I) (Fintype.card X) (Fintype.card Z) (Fintype.card V)
        (Fintype.card E) (Fintype.card W) (Fintype.card D) (Fintype.card L) c m)
      (hidden (Fintype.card I) (Fintype.card X) (Fintype.card Z) (Fintype.card V)
        (Fintype.card W) (Fintype.card D) (Fintype.card L) c m) := by
  let π := trim (I:=J) (A:=V)
  let T := base (variableBit (I:=J ⊕ V))
  let r (v : V) : Bit (Assignment (J ⊕ V)) := variableBit (.inr v)
  have h₁ := hpre.lift (π:=π) trim_surj extra_base
  have h₂ := (given (S:=T) Set.Subset.rfl).both h₁
  rw [zero_add] at h₂
  obtain ⟨out,h₃⟩ := Bnk.batch_checks hs ha hj ρ hρ (b:=b) d hb hc hd f hy
    (by omega) (π:=π) trim_surj (R:=T ∪ rebase π S) Set.subset_union_right
    (r:=r) (fun v => Or.inl (input _ _))
  apply hide_ports (h₃.prepend h₂) hw
  · intro x
    exact ⟨fun h => ⟨fun v => out v x,fun _ => rfl,h⟩,fun ⟨_,_,h⟩ => h⟩
  · intro x y z hy hz
    exact funext fun v => (hy.1 v).symm.trans (hz.1 v)

end Banks

end
end Typical.Circuit
