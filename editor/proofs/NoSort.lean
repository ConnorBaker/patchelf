import Main

theorem CommandLaw.noSort (first : String) (args : List String) :
    main ("--no-sort" :: first :: args) = main (first :: args) := rfl
