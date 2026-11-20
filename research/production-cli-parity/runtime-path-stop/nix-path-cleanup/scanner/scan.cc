#include "nix/store/path-references.hh"
#include <iostream>
int main(int argc,char**argv) {
  if(argc<3) return 2;
  nix::StorePathSet refs;
  for(int i=2;i<argc;++i) refs.insert(nix::StorePath(argv[i]));
  nix::NullSink sink;
  for(auto & p:nix::scanForReferences(sink,argv[1],refs)) std::cout<<p.to_string()<<'\n';
}
