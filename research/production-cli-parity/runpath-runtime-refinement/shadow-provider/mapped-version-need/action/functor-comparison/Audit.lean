import Trial
theorem request_laws : LawfulFunctor FunctorTrial.Request := inferInstance
theorem binding_laws : LawfulFunctor FunctorTrial.Binding := inferInstance
theorem field_laws : LawfulFunctor FunctorTrial.NameField := inferInstance
#print axioms request_laws
#print axioms binding_laws
#print axioms field_laws
