import SingleSolve.Exponent

noncomputable section
namespace SingleSolve
open MvPolynomial

/-- A common wire is a family of rational functions indexed by all fields
in the base universe. The gate choices below are shared across all fields. -/
structure Base where
  carrier : Type
  field : Field carrier
attribute [instance] Base.field
abbrev Wire (n : ℕ) := ∀ L : Base, Fr L.carrier n
def variableWire (n : ℕ) (i : Vars (Fin n)) : Wire n :=
  fun L => incl L.carrier n (X i)
def source (n : ℕ) : Set (Wire n) :=
  Set.range (Int.castRingHom (Wire n)) ∪ Set.range (variableWire n)

inductive Together (n : ℕ) : ℕ → Set (Wire n) → Prop
  | nil : Together n 0 (source n)
  | add {k T x y} : Together n k T → x ∈ T → y ∈ T → Together n (k+1) (insert (x+y) T)
  | sub {k T x y} : Together n k T → x ∈ T → y ∈ T → Together n (k+1) (insert (x-y) T)
  | mul {k T x y} : Together n k T → x ∈ T → y ∈ T → Together n (k+1) (insert (x*y) T)
  | div {k T} {x y : Wire n} : Together n k T → x ∈ T → y ∈ T → (∀ L, y L ≠ 0) →
      Together n (k+1) (insert (x/y) T)

variable {n k : ℕ} {T : Set (Wire n)}
set_option maxHeartbeats 1200000
lemma Together.at_field (p : Together n k T) (L : Base) :
    ∃ B, Run (incl L.carrier n '' inputs L.carrier (Fin n)) k B ∧ ∀ v ∈ T, v L ∈ B := by
  induction p with
  | nil =>
    refine ⟨_,.nil,?_⟩
    rintro _ (⟨z,rfl⟩|⟨i,rfl⟩)
    · refine ⟨C (z:L.carrier),.inl ⟨_,rfl⟩,?_⟩
      simp
    · exact ⟨X i,.inr ⟨_,rfl⟩,rfl⟩
  | add _ x y ih =>
    obtain ⟨_,p,h⟩ := ih
    refine ⟨_,p.add (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl rfl
    · exact .inr (h _ a)
  | sub _ x y ih =>
    obtain ⟨_,p,h⟩ := ih
    refine ⟨_,p.sub (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl rfl
    · exact .inr (h _ a)
  | mul _ x y ih =>
    obtain ⟨_,p,h⟩ := ih
    refine ⟨_,p.mul (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl rfl
    · exact .inr (h _ a)
  | div _ x y e ih =>
    obtain ⟨_,p,h⟩ := ih
    refine ⟨_,p.div (h _ x) (h _ y) (e L),?_⟩
    rintro _ (rfl|a)
    · exact .inl rfl
    · exact .inr (h _ a)

def reduceAt (n : ℕ) (L : Base) : Universal n →+* Fr L.carrier n :=
  IsLocalization.lift (reduce_unit (incl L.carrier n) (incl_inj L.carrier n))
def reduceAll (n : ℕ) : Universal n →+* Wire n := RingHom.pi (reduceAt n)

lemma reduceVar (n : ℕ) (i : Vars (Fin n)) :
    reduceAll n (uniVar n i) = variableWire n i := by
  funext L
  change reduceAt n L (uniVar n i) = _
  unfold reduceAt uniVar embed
  rw [IsLocalization.lift_eq,RingHom.comp_apply,MvPolynomial.map_X]
  rfl

lemma Plan.together {U : Set (Universal n)} (p : Plan (uniStart n) k U) :
    ∃ T, Together n k T ∧ ∀ x ∈ U, reduceAll n x ∈ T := by
  induction p with
  | nil =>
    refine ⟨_,.nil,?_⟩
    rintro _ (⟨z,rfl⟩|⟨i,rfl⟩)
    · exact .inl ⟨z,by simp⟩
    · exact .inr ⟨i,(reduceVar n i).symm⟩
  | add _ x y ih =>
    obtain ⟨_,p,h⟩ := ih
    refine ⟨_,p.add (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_add _ _ _)
    · exact .inr (h _ a)
  | sub _ x y ih =>
    obtain ⟨_,p,h⟩ := ih
    refine ⟨_,p.sub (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_sub _ _ _)
    · exact .inr (h _ a)
  | mul _ x y ih =>
    obtain ⟨_,p,h⟩ := ih
    refine ⟨_,p.mul (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_mul _ _ _)
    · exact .inr (h _ a)
  | @inv _ _ x y p hx e ih =>
    obtain ⟨_,r,h⟩ := ih
    have he (L : Base) : reduceAll n x L * reduceAll n y L = 1 := by
      change reduceAt n L x * reduceAt n L y = _
      rw [← map_mul,e,map_one]
    have hn (L : Base) := left_ne_zero_of_mul_eq_one (he L)
    have h1 : (1 : Universal n) ∈ uniStart n := .inl ⟨1,map_one _⟩
    refine ⟨_,r.div (h _ (p.subset h1)) (h _ hx) hn,?_⟩
    rintro _ (rfl|a)
    · left
      rw [map_one]
      funext L
      exact (eq_div_iff (hn L)).mpr (by rw [mul_comm,he]; rfl)
    · exact .inr (h _ a)

def AcrossFields : Task := fun n k =>
  ∃ T, Together n k T ∧ ∀ i, ∃ v ∈ T, ∀ L, Correct (incl L.carrier n) i (v L)
def AcrossCoordinate (i : IndexChoice) : Task := fun n k =>
  ∀ hn : 0 < n, ∃ T, Together n k T ∧ ∃ v ∈ T, ∀ L, Correct (incl L.carrier n) (i n hn) (v L)

lemma across_upper (h : UniformSolve n k) : AcrossFields n k := by
  obtain ⟨S,W,p,hw,e⟩ := h
  obtain ⟨_,r,g⟩ := p.together
  refine ⟨_,r,fun i => ⟨_,g _ (hw i i),fun L => ?_⟩⟩
  let f := incl L.carrier n
  let u := reduceAt n L
  have hx (j : Vars (Fin n)) : u (uniVar n j) = f (X j) := congrFun (reduceVar n j) L
  have ha : u.mapMatrix (uniA n) = f.mapMatrix (gen L.carrier (Fin n)) := by
    apply Matrix.ext; intro a b; exact hx (.inl (a,b))
  have hb : u.mapMatrix (uniB n) = Matrix.of (fun a _ => f (rhs L.carrier (Fin n) a)) := by
    apply Matrix.ext; intro a b; exact hx (.inr a)
  have eq := congrArg u.mapMatrix e
  rw [map_mul,ha,hb] at eq
  exact correct_matrix f (u.mapMatrix W) eq i

lemma across_one (i : IndexChoice) (h : AcrossFields n k) : AcrossCoordinate i n k := by
  obtain ⟨_,p,g⟩ := h
  exact fun hn => ⟨_,p,g _⟩

lemma across_lower {i : IndexChoice} (h : AcrossCoordinate i n k) : Coordinate ℚ i n k := by
  intro hn
  obtain ⟨_,p,v,hv,ok⟩ := h hn
  let L : Base := ⟨ℚ,inferInstance⟩
  obtain ⟨_,r,g⟩ := p.at_field L
  exact ⟨_,r,_,g _ hv,ok L⟩

theorem all_fields_exponent : exponent AcrossFields = 9/4 :=
  sandwich ℚ firstIndex _ (fun _ _ h => across_upper h)
    (fun _ _ _ h => across_lower (across_one _ h))

theorem all_fields_coordinate_exponent (i : IndexChoice) :
    exponent (AcrossCoordinate i) = 9/4 :=
  sandwich ℚ i _ (fun _ _ h => across_one i (across_upper h))
    (fun _ _ _ h => across_lower h)
end SingleSolve
end
