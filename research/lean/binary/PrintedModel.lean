import TwoLimits

/-!
# The occurring-variable model and the polynomial printed in the paper
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- No tautological clause. Every named variable occurs, in either sign. -/
def Occurring (F : CNF n) :=
  (∀ c ∈ F, ∀ v : Fin n, (v,true) ∈ c → (v,false) ∉ c) ∧
  ∀ v : Fin n, ∃ c ∈ F, ∃ b : Bool, (v,b) ∈ c

/-- A piece is charged in terms of its own clauses. -/
abbrev Resource := ∀ n : ℕ, CNF n → ℝ → Prop

def count : Resource := fun n G D => (G.card:ℝ) ≤ n*D
def slots : Resource := fun n G D => (Containers.literalCount G:ℝ) ≤ n*D
def sign : Resource := fun _ G D => ∀ l, (degree G l:ℝ) ≤ D
def variableCost : Resource := fun _ G D => ∀ v, (Containers.variableOcc G v:ℝ) ≤ D

def Possible (P : Resource) (ε D : ℝ) :=
  0 ≤ D ∧ ∃ (A : ℝ) (d n₀ : ℕ), 0 < A ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ F : CNF n, width 2 F → Occurring F →
    ∃ (M : ℕ) (G : Fin M → CNF n),
      (M:ℝ) ≤ A*(1+(n:ℝ))^d * (2:ℝ)^(ε*n) ∧
      covered G = sol F ∧ ∀ i, width 2 (G i) ∧ P n (G i) D

theorem used (hp : positiveInput 2 F) : Occurring F := by
  constructor
  · intro c hc v _ hv
    exact Bool.false_ne_true ((hp.1 c hc).2 _ hv)
  intro v
  obtain ⟨c,hc,hv⟩ := hp.2 v
  exact ⟨c,hc,true,hv⟩

theorem prefactor (ha : 0 < C) (d : ℕ) :
    PolyBound (fun n => C*(1+(n:ℝ))^d) := by
  refine ⟨C*2^d,d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) ha.le

theorem force {P : Resource} (hr : Resists ε D R) (ha : Possible P ε C) :
    ∃ (n : ℕ), 0 < n ∧ ∃ F G : CNF n, positiveInput 2 F ∧ Witness F G D R ∧ P n G C := by
  obtain ⟨_,A,d,n₀,hA,h⟩ := ha
  obtain ⟨n,⟨F,hf,hl⟩,hn,hp⟩ := ((hr.exact (prefactor hA d)).and_eventually
    ((eventually_ge_atTop n₀).and (eventually_gt_atTop 0))).exists
  obtain ⟨M,V,hM,he,hv⟩ := h n hn F (fun c hc => (hf.1 c hc).1.le) (used hf)
  obtain ⟨i,hi⟩ := hl M V hM he (fun i => (hv i).1)
  exact ⟨n,hp,F,V i,hf,hi,(hv i).2⟩

end
end Flagship.Binary.Paper
