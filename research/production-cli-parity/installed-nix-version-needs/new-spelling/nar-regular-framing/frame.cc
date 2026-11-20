#include "nix/store/path-references.hh"
#include "nix/util/archive.hh"
#include "nix/util/file-system.hh"
#include <fstream>
#include <iostream>
int main(int argc,char**argv) {
 if(argc<5) return 2;
 nix::StorePathSet refs;for(int i=4;i<argc;++i) refs.insert(nix::StorePath(argv[i]));
 nix::StringSink nar;
 auto found=nix::scanForReferences(nar,argv[1],refs);
 std::ofstream f(argv[2],std::ios::binary);f.write(nar.s.data(),nar.s.size());f.close();
 auto raw=nix::readFile(argv[1]);auto direct=nix::PathRefScanSink::fromPaths(refs);
 auto stride=std::stoull(argv[3]);if(!stride)return 3;
 for(size_t i=0;i<raw.size();i+=stride)direct(std::string_view(raw).substr(i,stride));
 for(auto&p:found)std::cout<<"nar "<<p.to_string()<<'\n';
 for(auto&p:direct.getResultPaths())std::cout<<"raw "<<p.to_string()<<'\n';
}
